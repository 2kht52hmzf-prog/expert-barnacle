#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <dlfcn.h>
#include <fcntl.h>
#include <filesystem>
#include <jni.h>

#include <random>
#include <unordered_map>
#include <map>
#include <set>
#include <deque>
#include <fstream>
#include <cstdint>
#include <vector>
#include <limits>
#include <string>
#include <thread>

#include <sys/types.h>
#include <sys/mman.h>
#include <signal.h>
#include <setjmp.h>
#include <sys/stat.h>
#include <string.h>
#include <unistd.h>
#include <unwind.h>
#include <cerrno>

#include <GLES/egl.h>

#include "backends/imgui_impl_opengl3.h"
#include "imgui.h"

#include "dobby.h"

#include "libil2cpp/il2cpp-api-types.h"
#include "libil2cpp/il2cpp-object-internals.h"

#include "libil2cpp/il2cpp.h"
#include "math/unity.h"
#include "offsets_1966.h" // Simple Sandbox 2 v1.9.66 (arm64) offsets
#include "tung_data.h" // [cam164] tung tung sahur mesh + texture
#include <algorithm>
#include <cassert>

#include "log.h"
#include <dirent.h> // [repack74] anti-crack APK dir scan

// ---- RELEASE hardening (repack74) ----
// REL_RELEASE=1: no Log tab, no metadata dump, no flight-recorder hooks,
// no integrity scan thread. LOGI/LOGE are compiled out in log.h unless
// MOD_DEBUG_LOG is defined. Set REL_RELEASE to 0 for a diagnostic build.
#ifndef REL_RELEASE
#define REL_RELEASE 1
#endif

// Encoded RVA literals: `libaddress + _RelOff(0xENCODED)` XOR-decodes at
// runtime. The volatile key stops the compiler from constant-folding the
// result back into a plain offset immediate in the shipped binary.
static inline uintptr_t _RelOff(uintptr_t enc)
{
    static volatile uintptr_t _k = 0xC2B2AE3D27D4EB4FULL;
    return enc ^ _k;
}

// extern "C"
// {
// #include <pattern/pattern.h>
// }

#include <mutex>
std::mutex imgui_input_mutex;

static void il2cpp_hook(const MethodInfo* info, Il2CppMethodPointer* fake, Il2CppMethodPointer** orig)
{
    MethodInfo* method = (MethodInfo*)info;

    *orig = (Il2CppMethodPointer *)method->methodPointer;
    method->methodPointer = (Il2CppMethodPointer)fake;
}

#define HOOK(m, f, o) \
    il2cpp_hook(m, (Il2CppMethodPointer*)f, (Il2CppMethodPointer**)&o)

EGLBoolean (*EglSwapBuffers)(EGLDisplay dpy, EGLSurface surface);
EGLBoolean _EglSwapBuffers(EGLDisplay dpy, EGLSurface surface);

// patched: pack invoke() args (pointers pass through, integers/NULL become pointer values)
template <typename T>
static void* invoke_arg_pack(T&& a)
{
    using D = std::decay_t<T>;
    if constexpr (std::is_pointer_v<D>)
    {
        return reinterpret_cast<void*>(a);
    }
    else if constexpr (std::is_array_v<D>)
    {
        return reinterpret_cast<void*>(a);
    }
    else
    {
        return reinterpret_cast<void*>(static_cast<intptr_t>(a));
    }
}

template <typename R, typename ...Args>
static R invoke(const MethodInfo* method, Il2CppObject* obj, Args &&...args)
{
    if (method == NULL)
        assert(method != NULL && "This method is null");
    if (API::il2cpp_runtime_invoke == NULL)
        return R{}; // patched: API not resolved yet, avoid NULL call

    constexpr size_t count = sizeof...(Args);
    if constexpr (count > 0)
    {
        void* params[count] { invoke_arg_pack(args)... };

        return reinterpret_cast<R>(API::il2cpp_runtime_invoke(method, obj, params, NULL));
    } else
    {
        return reinterpret_cast<R>(API::il2cpp_runtime_invoke(method, obj, NULL, NULL));
    }
}

struct Offset
{
    uint32_t il2cpp_value_box;
    uint32_t il2cpp_runtime_invoke;
    uint32_t il2cpp_class_get_method_from_name;
    uint32_t il2cpp_class_from_il2cpp_type;
    uint32_t il2cpp_type_get_object;
    uint32_t il2cpp_class_get_methods;
    uint32_t il2cpp_class_get_fields;
    uint32_t il2cpp_image_get_class;
    uint32_t il2cpp_domain_get;
    uint32_t il2cpp_thread_current;
    uint32_t il2cpp_thread_attach;
    uint32_t il2cpp_domain_get_assemblies;
    uint32_t il2cpp_init;
    uint32_t il2cpp_string_new;
    uint32_t il2cpp_object_new;
    uint32_t il2cpp_method_get_param_name;
    uint32_t il2cpp_array_new;
    uint32_t il2cpp_field_static_get_value;
    uint32_t il2cpp_thread_detach;
    uint32_t il2cpp_object_get_virtual_method;
    uint32_t il2cpp_field_static_set_value;
} Offset;

static std::atomic<uint8_t> bInitializedLoad = 0;
static std::atomic<uint8_t> s_InitializeGUI = 0;
std::atomic<int> g_EglSwapEntries{0}; // v7.2 sentinel: incremented at _EglSwapBuffers entry
static std::atomic<uint8_t> s_WaitingForLoad = 1;
static std::atomic<uint8_t> s_Standalone = 0; // patched: 1 = no game/il2cpp detected (test APK mode)

static Il2CppDomain *s_domain = NULL;

uintptr_t libaddress = 0x0;

void *my_il2cpp_object_unbox(Il2CppObject *obj)
{
    void* val = (void*)(((char*)obj) + sizeof(Il2CppObject));

    return val;
}

static void* g_il2cpp_handle = NULL;

void il2cpp_registry_api(uintptr_t address)
{
    // 1.9.66 (arm64, Unity 2022.3.62f2): libil2cpp.so exports ZERO il2cpp_*
    // symbols -- every export was renamed to a random 11-char name and most
    // API entries are wrapped by a protector stub that only allows callers
    // whose return address lies inside libil2cpp.so/libunity.so mappings
    // (ranges are parsed from /proc/self/maps by a __call_once init, stored
    // in BSS; outside callers hit brk #1). dlsym by name therefore returns
    // NULL for every API (the v2 crash: NULL call in il2cpp_create_runtime).
    //
    // Fix:
    //  1. Patch the protector's BSS globals (flag + two caller ranges) so
    //     any caller passes the check and the maps-parsing init is skipped.
    //  2. Resolve APIs by hard-coded RVA. The RVAs were mapped from a clean
    //     Unity 2022.3.62f2 libil2cpp.so (241 il2cpp_* exports, same count):
    //     the protected export block preserves the clean export address
    //     order 1:1, verified by matching wrapper bodies to clean bodies.
    if (address != 0)
    {
        volatile uint64_t* guard_flag = (volatile uint64_t*)(address + 0x4E317E0);
        volatile uint64_t* range1_lo  = (volatile uint64_t*)(address + 0x4E317E8);
        volatile uint64_t* range1_hi  = (volatile uint64_t*)(address + 0x4E317F0);
        volatile uint64_t* range2_lo  = (volatile uint64_t*)(address + 0x4E317F8);
        volatile uint64_t* range2_hi  = (volatile uint64_t*)(address + 0x4E31800);
        *range1_lo = 0;
        *range1_hi = ~0ULL;
        *range2_lo = 0;
        *range2_hi = ~0ULL;
        __sync_synchronize();
        *guard_flag = ~0ULL; // -1: wrapper fast-path skips __call_once init
        __sync_synchronize();
        LOGI("[+] il2cpp caller-check bypassed (flag+caller ranges patched)");
    }

    if (g_il2cpp_handle == NULL)
        g_il2cpp_handle = dlopen("libil2cpp.so", RTLD_LAZY | RTLD_NOLOAD);

#define RESOLVE_API_OFF(name, off)                                                     \
    do {                                                                               \
        API::name = (decltype(API::name))(g_il2cpp_handle ? dlsym(g_il2cpp_handle, #name) : NULL); \
        if (API::name == NULL && address != 0)                                         \
            API::name = (decltype(API::name))(address + (off));                        \
    } while (0)

    RESOLVE_API_OFF(il2cpp_init,                        0x1DDD64C);
    RESOLVE_API_OFF(il2cpp_domain_get,                  0x1DE0F6C);
    RESOLVE_API_OFF(il2cpp_domain_get_assemblies,       0x1DE1028);
    RESOLVE_API_OFF(il2cpp_array_new,                   0x1DDE3C0);
    RESOLVE_API_OFF(il2cpp_class_from_il2cpp_type,      0x1DDEE3C);
    RESOLVE_API_OFF(il2cpp_class_get_fields,            0x1DDF13C);
    RESOLVE_API_OFF(il2cpp_class_get_methods,           0x1DDF5A4);
    RESOLVE_API_OFF(il2cpp_class_get_method_from_name,  0x1DDF660);
    RESOLVE_API_OFF(il2cpp_field_static_get_value,      0x1DE1EBC);
    RESOLVE_API_OFF(il2cpp_field_static_set_value,      0x1DE1F78);
    RESOLVE_API_OFF(il2cpp_method_get_param_name,       0x1DE3984);
    RESOLVE_API_OFF(il2cpp_object_get_virtual_method,   0x1DE4460);
    RESOLVE_API_OFF(il2cpp_object_new,                  0x1DE451C);
    RESOLVE_API_OFF(il2cpp_object_unbox,                0x1DE45E4);
    RESOLVE_API_OFF(il2cpp_value_box,                   0x1DE469C);
    RESOLVE_API_OFF(il2cpp_runtime_invoke,              0x1DE4D58);
    RESOLVE_API_OFF(il2cpp_string_new,                  0x1DE51B0);
    RESOLVE_API_OFF(il2cpp_thread_current,              0x1DE5608);
    RESOLVE_API_OFF(il2cpp_thread_attach,               0x1DE560C);
    RESOLVE_API_OFF(il2cpp_thread_detach,               0x1DE56C4);
    RESOLVE_API_OFF(il2cpp_type_get_object,             0x1DE5FD4);
    RESOLVE_API_OFF(il2cpp_image_get_class,             0x1DE6CE4);
    RESOLVE_API_OFF(il2cpp_class_get_name,              0x1DDF730); // v7 diag
    RESOLVE_API_OFF(il2cpp_image_get_name,              0x1DE6A00); // v7 diag
#undef RESOLVE_API_OFF

    if (API::il2cpp_domain_get == NULL || API::il2cpp_runtime_invoke == NULL ||
        API::il2cpp_domain_get_assemblies == NULL || API::il2cpp_image_get_class == NULL)
        LOGE("[!] il2cpp_registry_api: some critical il2cpp APIs failed to resolve");
    else
        LOGI("[+] il2cpp API resolved (base=%p domain_get=%p runtime_invoke=%p)",
             (void*)address, (void*)API::il2cpp_domain_get, (void*)API::il2cpp_runtime_invoke);
}

#include <string>
#include <vector>

std::string to_string(Il2CppString* str)
{
    if (!str) return "";

    std::string utf8;
    for (int i = 0; i < str->length; i++) {
        uint16_t c = str->chars[i];

        if (c < 0x80) {
            utf8 += (char)c;
        } else if (c < 0x800) {
            utf8 += (char)(0xC0 | (c >> 6));
            utf8 += (char)(0x80 | (c & 0x3F));
        } else {
            utf8 += (char)(0xE0 | (c >> 12));
            utf8 += (char)(0x80 | ((c >> 6) & 0x3F));
            utf8 += (char)(0x80 | (c & 0x3F));
        }
    }
    return utf8;
}

Il2CppThread* il2cpp_attach()
{
    if (API::il2cpp_domain_get == NULL) // patched: API not registered yet (standalone / early frames)
        return nullptr;
    s_domain = API::il2cpp_domain_get();
    if (s_domain == NULL)
        return nullptr;

    return API::il2cpp_thread_attach(s_domain);
}

void il2cpp_detach(Il2CppThread* thread)
{
    API::il2cpp_thread_detach(thread);
}

static std::unordered_map<std::string, int> s_WeaponMap;

/*
 Rocket; // 0x0
 Grenade; // 0x0
 Dynamit; // 0x0
 Bannan; // 0x0
 Beer02; // 0x0
 Cash; // 0x0
 ChickenMeat; // 0x0
 Pizza; // 0x0
 SnowBall; // 0x0
 RocketPoint; // 0x0
 RockItem; // 0x0
 ChickenGrenade; // 0x0
 Kunai; // 0x0
 DanceGrenade; // 0x0
 Bolt_Stalker; // 0x0
 WW2_Grenade; // 0x0
 Smock; // 0x0
 Flash; // 0x0
 */
typedef struct WeaponExplossionSettings
{
    std::string name;
    Vector3 radius;
    Vector3 force;
    Vector3 damage;
} WeaponExplossionSettings;

static WeaponExplossionSettings s_WeaponExplossionSettingsList[2] = {
    {
        WeaponExplossionSettings{"Rocket", {0.0f, 0.0f, 960.0f}, {0.0f, 0.0f, 512000.0f}, Vector3{1.0f, 0.0f, 2.0f}},
    },
    {
        WeaponExplossionSettings{"Rocket", {0.0f, 0.0f, 960.0f}, {0.0f, 0.0f, 512000.0f}, Vector3{1.0f, 0.0f, 2.0f}},
    }
};

// class
static Il2CppClass* Vector3_class = NULL;
static Il2CppClass* String_class = NULL;
static Il2CppClass* Single_class = NULL;
static Il2CppClass* Object_class = NULL;
static Il2CppClass* Int32 = NULL;
static Il2CppClass* Int16 = NULL;
static Il2CppClass* Byte110 = NULL; // [repack110] System.Byte (hat pHs / backpack pBs props)
static Il2CppClass* Byte = NULL;


static Il2CppClass* ObscuredShort_class = NULL;

// SceneManager
const MethodInfo* SceneManager_GetActiveScene = NULL;
const MethodInfo* SceneManager_LoadScene = NULL;

// Resources
const MethodInfo* Resources_FindObjectsOfTypeAll = NULL;
const MethodInfo* Resources_Load = NULL;

// Object
static const MethodInfo* Object_FindObjectsOfType = NULL;
static const MethodInfo* Object_Instantiate = NULL;
static const MethodInfo* Object_DestroyImmediate = NULL;
static const MethodInfo* Object_Destroy = NULL;

// Component
static const MethodInfo* Component_get_gameObject = NULL;
static const MethodInfo* Component_get_transform = NULL;
static const MethodInfo* Component_GetComponent = NULL;

// Transform
static const MethodInfo* Transform_set_position = NULL;
static const MethodInfo* Transform_get_position = NULL;
static const MethodInfo* Transform_set_rotation = NULL;

// GameObject
static const MethodInfo* GameObject_GetComponent = NULL;

// PhotonNetwork
static const MethodInfo* PhotonNetwork_get_CurrentRoom = NULL;
static const MethodInfo* PhotonNetwork_get_LocalPlayer = NULL;
static const MethodInfo* PhotonNetwork_get_PlayerList = NULL;
static const MethodInfo* PhotonNetwork_Instantiate = NULL;
static const MethodInfo* PhotonNetwork_get_InRoom = NULL;
static const MethodInfo* PhotonNetwork_RaiseEventInternal = NULL;

// PhotonView
static void (*PhotonView_RPC)(uintptr_t, Il2CppString*, Il2CppObject*, Il2CppArray*);

// bl_PlayerCanvas
static const MethodInfo* bl_PlayerCanvas_get_Instance = NULL;
static const MethodInfo* bl_PlayerCanvas_OnChangeWeapon = NULL;

// Type
const MethodInfo* Type_GetType = NULL;

// Hashtable
const MethodInfo* Hashtable_set_Item = NULL;
const MethodInfo* Hashtable_get_Item = NULL;
const MethodInfo* Hashtable_ToString = NULL;

// Player
const MethodInfo* Player_SetCustomProperties = NULL;

// DirectMethod
void (*ObscuredString_ObscuredString)(uintptr_t, Il2CppString*);

void (*ObscuredFloat_ObscuredFloat)(uintptr_t, float);

void (*ObscuredInt_ObscuredInt)(uintptr_t, int);

void (*ObscuredBool_ObscuredBool)(uintptr_t, bool);

static FieldInfo* RaiseEventOptions_Default = NULL;
static FieldInfo* SendOptions_SendReliable = NULL;

static Il2CppClass* Hashtable = NULL;

static std::string s_SelectedWeaponName = "AK-47";
static int s_SelectedWeaponID = 2;

static uintptr_t s_PlayerNetworkLocalPlayer = 0x0;
static uintptr_t g_movementInst66 = 0; // [repack66] local movement controller (for InfJump grounded force)
static uintptr_t s_localPlayerHealth = 0; // repack51: local PlayerHealth (PlayerNetwork+0x60)

static std::vector<uintptr_t> s_PlayersList;
static std::vector<uintptr_t> s_VehicleList;
static uintptr_t s_LocalVehicle = 0;
static const MethodInfo* g_mOnPlayerProps = NULL;   // [repack62] Player.OnPlayerPropertiesUpdate
static const MethodInfo* g_mSetText = NULL;         // [repack62] UnityEngine.UI.Text.set_text
static const MethodInfo* g_mGetChild = NULL;        // [repack62] Transform.GetChild(int)
static int g_adminCardsCounted = 0;                 // [repack62] Admin Spoof in-game card injection counter
static Il2CppClass* g_BaseManagerKlass = NULL;      // [repack62] BaseManager class (singleton access)
static const MethodInfo* g_mGetText = NULL;         // [repack62] UnityEngine.UI.Text.get_text
static const MethodInfo* g_mGetChildCount = NULL;   // [repack62] Transform.get_childCount
static const MethodInfo* g_mGetCompsInChildren = NULL; // [repack62] GameObject.GetComponentsInChildren(Type)
static Il2CppObject* g_textTypeObj62 = NULL;        // [repack62] cached System.Type for UnityEngine.UI.Text

template <typename T>
static Il2CppObject* value_box(Il2CppClass*klass, T value)
{
    return il2cpp_value_box(klass, &value);
}

// (System.Byte)0=(System.String)PlayerNetwork4,
// (System.Byte)1=(UnityEngine.Vector3)(114.14, 2.29, 32.82),
// (System.Byte)4=(System.Int32[])System.Int32[],
// (System.Byte)5=(System.Object[])System.Object[],
// (System.Byte)6=(System.Int32)622792365,
// (System.Byte)7=(System.Int32)26403


void SetInstantiateHashtable(Il2CppObject* hashtable, uint8_t key, Il2CppObject* value)
{
    invoke<Il2CppObject*>(Hashtable_set_Item, hashtable, API::il2cpp_value_box(Byte, &key), value);
}

/*
static bool MyInstantiate(const char* prefabName, Vector3 position, std::vector<int> targets)
{
    Il2CppObject* localPlayer = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);

    int viewID = ((int(*)(int))(libaddress + _RelOff(0xC2B2AE3D24E1B82BULL)))(*(int*)((uintptr_t)localPlayer + 0xc));

    int time = ((int(*)(void))(libaddress + _RelOff(0xC2B2AE3D24E1DA0FULL)))();

    auto eventData = il2cpp_object_new(Hashtable);
    SetInstantiateHashtable(eventData, 0, (Il2CppObject*)il2cpp_string_new(prefabName));
    SetInstantiateHashtable(eventData, 1, (Il2CppObject*)il2cpp_value_box(Vector3_class, &position));
    SetInstantiateHashtable(eventData, 4, (Il2CppObject*)il2cpp_array_new(Int32, 0));
    SetInstantiateHashtable(eventData, 5, (Il2CppObject*)il2cpp_array_new(Object_class, 0));
    SetInstantiateHashtable(eventData, 6, (Il2CppObject*)il2cpp_value_box(Int32, &time));
    SetInstantiateHashtable(eventData, 7, (Il2CppObject*)il2cpp_value_box(Int32, &viewID));

    auto RaiseEventOptions = lib::il2cpp_find_class("Photon.Realtime", "RaiseEventOptions");

    Il2CppObject* raiseEventOptions;
    il2cpp_field_static_get_value(RaiseEventOptions_Default, &raiseEventOptions);

    // auto raiseEventOptions = il2cpp_object_new(RaiseEventOptions);
    // ((void (*)(Il2CppObject*))(libaddress + _RelOff(0xC2B2AE3D24E0E2D7ULL)))(raiseEventOptions);

    // EventCaching
    *(uint8_t*)((uintptr_t)raiseEventOptions + 0x8) = 5;

    // ReceiverGroup
    *(uint8_t*)((uintptr_t)raiseEventOptions + 0x10) = 0;

    {
        auto TargetActors = (Il2CppArraySize*)il2cpp_array_new(Int32, targets.size());
        *(Il2CppObject**)((uintptr_t)raiseEventOptions + OFF_RaiseEventOptions_TargetActors) = TargetActors;

        int32_t* objs = (int32_t*)TargetActors->vector;
        for (size_t i=0;i<targets.size();i++)
            objs[i] = targets[i];
    }

    SendOptions options;
    il2cpp_field_static_get_value(SendOptions_SendReliable, &options);

    auto SendOptions_Class = lib::il2cpp_find_class("ExitGames.Client.Photon", "SendOptions");
    Il2CppObject* sendOptionsBoxed = il2cpp_value_box(SendOptions_Class, &options);

    auto eventCode = value_box(Byte, (uint8_t)202);

    auto result = invoke<Il2CppObject*>(PhotonNetwork_RaiseEventInternal, NULL, eventCode, eventData, raiseEventOptions, sendOptionsBoxed);

    return *(bool*)il2cpp_object_unbox(result);
}
*/

struct Menu
{
    struct Game
    {
        bool bVipAccount = true;
        bool bAntiKicked = true;
        bool bPhotonProtect = true;
        bool bSpawnHack = false;
        bool bNoChatCD = true;
        bool bRhBuild = true;      // [repack104] Room Hack: CanBuild
        bool bRhVehicle = true;    // [repack104] Room Hack: CanSpawnVehicle
        bool bRhDJump = true;      // [repack104] Room Hack: CanDoubleJump
        bool bRhSaveMap = true;    // [repack104] Room Hack: CanSaveMap
        bool bRhAttack = true;     // [repack104] Room Hack: CanAttack
        bool bRhNpc = true;        // [repack104] Room Hack: CanSpawnNPCAggresive
        bool bPrivateBypass = false; // [repack105] ignore private-mode ownership checks
        bool bPetKeepAll = true;   // [repack107] previous pets are not destroyed on new spawn
        int iPetRepeat = 1;        // [repack107] spawns per click
        bool bAdminSpoof = true;
        bool bSpinBot = false;                     // [repack65]
        float fSpinSpeed = 360.0f;                 // [repack65] deg/sec
        bool bRopeRequiem = false;                 // [repack92]
        float fRopeRange94 = 1000.0f;              // [repack94] native rope raycast range (m)
        bool bInfJump = false;                     // [repack65]
        bool bSkyColor = false;                    // [repack65]
        float skyColor[3] = {0.55f, 0.35f, 0.75f}; // [repack65] RGB
        bool bUnlockRoom = true;
        bool bInAppSpoof = true; // [repack112] ext-style InApp spoof: ObscuredPrefs purchase keys = owned
        bool bSpamChat115 = false;  // [repack115] ext AutoSpamChat: rotating chat spam
        float fSpamCD115 = 0.5f;    // [repack115] spam interval, seconds
        bool bAdminAccount = false;
        bool bPlatformSpoof = false; // [repack121] ext Device Spoof: Photon prop "f" (Int16 platform)
        int iPlatform121 = 0;        // [repack121] 0=Android 1=IPhone 2=Windows 3=None (ext s_playerDevices order)
        bool bDeviceIdSpoof = false; // [repack122] device id = "t.me/octohookv2" (SystemInfo + Photon prop "a")
        bool bMainMenuMusic = false; // [music127] custom MainMenu track (Settings tab)
        bool bBreakPlayers = false;    // [cam137] Break Players: hijack their player view -> physgun/held items glitch
        bool bBreakAllPlayers = true;  // [cam137] apply to everyone except the friends list
        bool bCamForce131 = true;      // [cam137] also broadcast the ownership update (cheap, harmless)
        bool bLookAtMe137 = false;     // [cam137] extra: RPCPlayerLookBuild on the target (WIP)
        bool bBreakChat138 = true;     // [cam138] Break Players: flood the room chat
        bool bBreakAnim138 = true;     // [cam138] Break Players: spam anim/RPC on their view
        bool bBreakLag138 = false;     // [cam138] Break Players: fat targeted events (may get you kicked)
        int iSpawnCount138 = 1;        // [cam138] props per spawn (Spawn Hack)
        bool bLagSpam139 = false;      // [cam139] Server Lag: network object spam near players
        int  iLagCount139 = 3;         // [cam139] objects per player per burst
        int  iLagRate139 = 2;          // [cam139] bursts per second
        bool bLagAllPlayers139 = true; // [cam139] spawn near every player (else: near me)
        bool bLagPigs139 = false;      // [cam139] endless pigs / NPC loop
        float fLagInterval144 = 2.0f;  // [cam144] Server Lag: one knob - seconds between bursts
        bool bDestroyTheir144 = false; // [cam144] Break Players: destroy every Photon object they own
        bool bLagAtMe146 = false;      // [cam146] also spawn props at me (solo testing)
        bool bAutoMaster150 = true;    // [cam150] become master client when a spawn needs it
        bool bRoomChaos144 = false;    // [cam144] Break Players: flip master client / room host (lobby chaos)
        bool bLagChase139 = false;     // [cam139] spawned objects crawl after players

    } Game;

    struct Player
    {
        bool bGodMod = false;
        bool bGhostMode = false;
        bool bGhostModeChange = false;
        int skinID = 0;
        int hatID = 0;        // [repack110] hat skin id (Photon prop "pHs", Byte)
        int backpackID = 0;   // [repack110] backpack skin id (Photon prop "pBs", Byte)
        int weaponID = 0;     // [repack110] weapon-in-hand BaseData.itemID
        bool bFovHack = false; // [repack117] ext FovHack (camera field of view)
        float fFov = 90.0f;    // [repack117] target FOV degrees
        bool bFly = false;     // [repack119] fly toward camera forward
        float fFlySpeed = 25.0f; // [repack119] fly speed m/s
        float speed;
        bool  bTung163 = false;     // [cam163] local-only spinning model
        float fTungSize163 = 1.0f;  // [cam163] model scale
        bool  bTungHide163 = true;  // [cam164] hide own model when swapped
    } Player;

    struct Weapon
    {
        bool bInfinityBullet = false;
        bool bFireRate = false;
        bool bHitKill = false;
        bool bAimBot = false;
        bool bDamage = false;
        int damage = 100;
        float fov = 0.20f;
        float fovMissile = 1.0f;
    } Weapon;

    struct AntiCheat
    {
        bool bAllPlayers = true;
        bool bSpammerChat = true;
        bool bSpammerProps = true;
        bool bCloseConnection = true;
        bool bAutoCrashCheater = true;
        bool bAimKill = true;
        bool bSkin = true;
    } AntiCheat;

    struct esp
    {
        bool line = true;
        bool target = true;
        bool jumpWave = false; // [repack90] landing wave ring at player feet
        bool box = false;        // [repack79] styled box ESP
        bool nameDist = true;    // [repack79] nickname + distance on box
    } esp;

    struct enemy
    {
        float radius = 0.0f;
        bool bAimKill = false;
        bool bLockPlayerInChair = false;
    } enemy;

    struct tank
    {
        bool bInfinityBullet = false;
        bool bFireRate = false;
        bool bCarGod = false;
        bool bTankHack = false; // [repack110] external-style tank hack
    } tank;
} Menu;

// [cam137] Break Players targeting helpers (defined further down)
static bool _OctoIsLocalSetup(uintptr_t inst); // [cam145] fwd
static int _MyActor146(); // [cam146] fwd (premium page reads it)
static void _Bt137DrawTargets137();
static void _Bt137DrawFriends137();

// ===== [repack89] Velocity-style menu (test) =====
// Port of the Velocity_Android ImGui source look (icon rail + topbar +
// glass cards + custom widgets + pill watermark) adapted to OctoHook/SSB2.
// Rollback: native-lib.cpp.bak89pre (repack88 HolyUI) / .bak88pre (repack87).
#include <ctime>

static float g_velS89 = 1.6f;
// [cam141] premium licensing state (declared early: the watermark reads it)
static bool g_prem141 = false;        // premium unlocked
static bool g_premNoKey141 = false;   // user pressed "No key" -> free build
static bool g_premInit141 = false;    // cfg loaded once
static int  g_premState141 = 0;       // 0 idle / 1 activating / 2 error / 3 ok
static int  g_premDays141 = 0;
static long long g_premExp141 = 0;    // device clock, ms
static char g_premKey141[64] = {0};
static char g_premMsg141[192] = {0};
// [cam151] custom room creation (game's own bl_CreateGame flow)
static char g_roomName151[48] = "OctoHook";
static char g_roomPass151[24] = {0};
static bool g_forceRu151 = true;
static uintptr_t g_createGame151 = 0;
static const char* kRoomName152 = "@octohookv2";
static const char* kRoomPass152 = "@octohookv2";
static const char* kRegions152[] = {"ru", "eu", "us", "asia", "jp", "kr", "hk", "au", "in", "tr", "sa", "cae", "usw"};
static const int   kRegionCount152 = (int)(sizeof(kRegions152) / sizeof(kRegions152[0]));
static int   g_regionIdx152 = 0;
static int   g_srvCount152 = 2;
static float g_hold152 = 3.0f;
static int   g_q152State = 0;
static int   g_q152Idx = 0;
static int   g_q152Made = 0;
static int   g_q152Max = 1;
static bool  g_tool152 = true;
static const char* g_curRegion152 = "";
static char  g_q152Msg152[128] = "idle";
static std::chrono::steady_clock::time_point g_q152Stamp{};
static const uintptr_t RVA_Photon_Disconnect152 = 0x3C2E4F8;
static const uintptr_t RVA_Photon_IsConnected152 = 0x3C2A480;
static const uintptr_t RVA_Photon_InRoom152 = 0x3C24598;
static const uintptr_t RVA_Photon_LeaveRoom152 = 0x3C31628;
static const uintptr_t RVA_CG_SaveName152 = 0x232E634;
static const uintptr_t RVA_CG_PlayerCount152 = 0x232EA00;
// [cam153/154] extra photon hosts
static const int kBotMax153 = 10;
static Il2CppObject *g_bots153[kBotMax153] = {0};
static int  g_bots153State[kBotMax153] = {0};
static int  g_bots153Tick[kBotMax153] = {0};
static int  g_bots153N = 0;
static int  g_bots153Ok = 0;
static bool g_bots153Run = false;
static std::thread g_bots153Thread;
static Il2CppObject *g_tplOpts153 = NULL;
static Il2CppObject *g_tplLobby153 = NULL;
static bool g_tplGot153 = false;
static Il2CppClass *kLBC153 = NULL, *kAuth153 = NULL, *kERP153 = NULL, *kRO153 = NULL, *kPN153 = NULL;
static Il2CppClass *kHT153 = NULL, *kStr153 = NULL;
static Il2CppObject *g_defOpts153 = NULL;
// [cam155] lobby cleaner: hide every room from the browser for everyone
static std::mutex g_rooms155Mx;
static std::vector<std::string> g_rooms155;
static bool g_hide155Run = false;
static std::thread g_hide155Thread;
static int  g_hide155Done = 0;
static int  g_hide155Fail = 0;
static char g_hide155Msg[128] = "idle";
static void _HideStart155();
static void _HideStop155();
static const char* kPremCfg141 = "/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook/premium.cfg";
static const char* kPremApi141 = "https://octohook-keys.vercel.app/api/activate";
// [cam146] live counters for the premium page (so a screenshot tells us what is
// actually happening: who is targeted, how many views were claimed, spawns done)
static int g_bt146Targets = 0;
static int g_bt146Claimed = 0;
static int g_spam146Last = 0;
static int g_spam146Total = 0;
static std::vector<int16_t> s_ids147;    // [cam147] prop spawn ids learned from the game
static std::vector<int16_t> s_npcIds147; // [cam147] NPC spawn ids learned from the game
static std::map<int16_t, std::string> s_name150; // [cam150] id -> prefab/nameID (for non-master spawn)

static int g_velTheme89 = 0;
static ImU32 g_velAccent89 = IM_COL32(173, 192, 255, 255);
static ImU32 g_velDark89 = IM_COL32(17, 17, 17, 255);
static ImU32 g_velText89 = IM_COL32(221, 229, 255, 255);
static ImU32 g_velElev89 = IM_COL32(31, 31, 35, 255);
static ImU32 g_velDim89 = IM_COL32(173, 192, 255, 145);
static ImU32 g_velCardBg89 = IM_COL32(17, 17, 17, 240);

struct VelTheme89 { ImU32 accent, dark, text, elev; };
static const VelTheme89 kVelThemes89[5] = {
    {IM_COL32(173, 192, 255, 255), IM_COL32(17, 17, 17, 255), IM_COL32(221, 229, 255, 255), IM_COL32(31, 31, 35, 255)},
    {IM_COL32(190, 164, 255, 255), IM_COL32(18, 17, 23, 255), IM_COL32(235, 229, 255, 255), IM_COL32(34, 31, 43, 255)},
    {IM_COL32(122, 224, 181, 255), IM_COL32(14, 20, 19, 255), IM_COL32(222, 246, 238, 255), IM_COL32(25, 39, 35, 255)},
    {IM_COL32(255, 171, 112, 255), IM_COL32(22, 17, 15, 255), IM_COL32(255, 232, 214, 255), IM_COL32(43, 32, 26, 255)},
    {IM_COL32(210, 214, 224, 255), IM_COL32(18, 18, 20, 255), IM_COL32(232, 235, 242, 255), IM_COL32(35, 35, 39, 255)},
};
static void Vel89_SetTheme(int i)
{
    if (i < 0 || i > 4) i = 0;
    g_velTheme89 = i;
    const VelTheme89& t = kVelThemes89[i];
    g_velAccent89 = t.accent;
    g_velDark89 = t.dark;
    g_velText89 = t.text;
    g_velElev89 = t.elev;
    g_velDim89 = (t.accent & ~IM_COL32_A_MASK) | (145u << IM_COL32_A_SHIFT);
    g_velCardBg89 = (t.dark & ~IM_COL32_A_MASK) | (240u << IM_COL32_A_SHIFT);
}
// [cam159] shared celerity palette / scale / icon glyphs, used by both the
// ported elements (VelToggle89 et al) and the shell.
#define CEL_CHECK   "\xef\x80\x8c"
#define CEL_XMARK   "\xef\x80\x8d"
#define CEL_CHEV    "\xef\x81\xb8"
#define CEL_EYE     "\xef\x81\xae"
#define CEL_BOLT    "\xef\x83\xa7"
#define CEL_COG     "\xef\x80\x93"
#define CEL_GLOBE   "\xef\x82\xac"
#define CEL_USERS   "\xef\x94\x80"
#define CEL_CHART   "\xef\x88\x81"
#define CEL_WIFI    "\xef\x87\xab"
#define CEL_CLOCK   "\xef\x80\x97"
#define CEL_CROSS   "\xef\x81\x9b"
#define CEL_USER    "\xef\x80\x87"
#define CEL_STAR    "\xef\x80\x85"
#define CEL_CAR     "\xef\x86\xb9"
#define CEL_WRENCH  "\xef\x82\xad"

static const ImU32 CEL_C_TEXT    = IM_COL32(205, 205, 205, 255);
static const ImU32 CEL_C_TEXTBR  = IM_COL32(245, 245, 245, 255);
static const ImU32 CEL_C_TEXTDIM = IM_COL32(105, 105, 110, 255);
static const ImU32 CEL_C_SECTION = IM_COL32(25, 25, 25, 255);
static const ImU32 CEL_C_BOXBORD = IM_COL32(42, 42, 42, 255);
static const ImU32 CEL_C_CBBG    = IM_COL32(24, 24, 24, 255);
static const ImU32 CEL_C_CBBORD  = IM_COL32(38, 38, 38, 255);
static const ImU32 CEL_C_TRACK   = IM_COL32(43, 43, 43, 255);
static const ImU32 CEL_C_WHITE   = IM_COL32(245, 245, 245, 255);

static ImVec4 g_celAcc157 = ImVec4(188.0f / 255.0f, 130.0f / 255.0f, 187.0f / 255.0f, 1.0f);
static float  g_scaleMul157 = 1.0f;      // [cam162] user menu scale multiplier
static bool   g_celWmOn157 = true;       // [cam162] watermark pill on/off
static int    g_celWmElems157 = 7;       // [cam162] bit0 fps, bit1 players, bit2 clock
static float  g_celScale157 = 1.3f;
static ImFont* g_celFont157 = nullptr;
static ImFont* g_celBold157 = nullptr;

static inline ImU32 CelAcc157(int a = 255)
{
    return IM_COL32((int)(g_celAcc157.x * 255.0f), (int)(g_celAcc157.y * 255.0f),
                    (int)(g_celAcc157.z * 255.0f), a);
}
static inline ImU32 CelLerp157(ImU32 a, ImU32 b, float t)
{
    t = t < 0.0f ? 0.0f : (t > 1.0f ? 1.0f : t);
    int r = (int)((a & 0xFF) + ((b & 0xFF) - (a & 0xFF)) * t);
    int g = (int)(((a >> 8) & 0xFF) + (((b >> 8) & 0xFF) - ((a >> 8) & 0xFF)) * t);
    int bl = (int)(((a >> 16) & 0xFF) + (((b >> 16) & 0xFF) - ((a >> 16) & 0xFF)) * t);
    int al = (int)(((a >> 24) & 0xFF) + (((b >> 24) & 0xFF) - ((a >> 24) & 0xFF)) * t);
    return IM_COL32(r, g, bl, al);
}
template <class T> static inline T celmin159(T a, T b) { return a < b ? a : b; }
template <class T> static inline T celmax159(T a, T b) { return a > b ? a : b; }
template <class T> static inline T celclamp159(T v, T mn, T mx) { return v < mn ? mn : (v > mx ? mx : v); }

static ImU32 VelAlpha89(ImU32 c, int a)
{
    if (a < 0) a = 0;
    if (a > 255) a = 255;
    return (c & ~IM_COL32_A_MASK) | ((ImU32)a << IM_COL32_A_SHIFT);
}
static float VelAnim89(std::unordered_map<ImGuiID, float>& m, ImGuiID id, bool on, float speed)
{
    float& f = m[id];
    float target = on ? 1.0f : 0.0f;
    float dt = ImGui::GetIO().DeltaTime;
    if (dt <= 0.0f || dt > 0.25f) dt = 0.016f;
    float k = speed * dt;
    if (k > 1.0f) k = 1.0f;
    f += (target - f) * k;
    if (fabsf(target - f) < 0.002f) f = target;
    return f;
}

static void OctoMusicTick();
static bool OctoMusicListMediaStoreAudio(std::vector<std::string>& out);
static void OctoMusicEnsureMediaPermission();
static void OctoMusicRecordScene(const std::string& scene);

static bool VelToggle89(const char* label, bool* v)
{
    // [cam159] celerity checkbox: 20u box, 5u radius, accent wipe + check glyph
    float S = g_celScale157;
    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImGuiID id = ImGui::GetID(label);
    float w = ImGui::GetContentRegionAvail().x;
    const float rowH = 28.0f * S, cb = 20.0f * S;
    ImVec2 p = ImGui::GetCursorScreenPos();
    ImGui::PushID(id);
    bool clicked = ImGui::InvisibleButton("##celcheck159", ImVec2(w, rowH));
    ImGui::PopID();
    bool changed = false;
    if (clicked && v) { *v = !*v; changed = true; }
    bool on = (v && *v);
    static std::unordered_map<ImGuiID, float> s_anim;
    float t = VelAnim89(s_anim, id, on, 10.0f);
    ImVec2 c0(p.x + 4.0f * S, p.y + (rowH - cb) * 0.5f);
    ImVec2 c1(c0.x + cb, c0.y + cb);
    dl->AddRectFilled(c0, c1, CelLerp157(CEL_C_CBBG, CelAcc157(), t), 5.0f * S);
    dl->AddRect(c0, c1, CelLerp157(CEL_C_CBBORD, CelAcc157(), t), 5.0f * S, 0, 1.0f);
    if (t > 0.02f)
    {
        ImVec2 ts = ImGui::CalcTextSize(CEL_CHECK);
        dl->AddText(ImVec2(c0.x + (cb - ts.x) * 0.5f, c0.y + (cb - ts.y) * 0.5f),
                    IM_COL32(255, 255, 255, (int)(255.0f * t)), CEL_CHECK);
    }
    ImU32 labC = CelLerp157(CEL_C_TEXT, CEL_C_TEXTBR, t);
    dl->AddText(ImVec2(c0.x + cb + 9.0f * S, p.y + (rowH - ImGui::GetTextLineHeight()) * 0.5f), labC, label);
    return changed;
}

static bool VelSliderFloat89(const char* label, float* v, float lo, float hi, const char* fmt = "%.3f")
{
    // [cam159] celerity slider: label left, value right, 5u track, capsule knob
    float S = g_celScale157;
    if (!v) return false;
    if (hi < lo) { float tmp = lo; lo = hi; hi = tmp; }
    float before = *v;
    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImGuiID id = ImGui::GetID(label);
    float w = ImGui::GetContentRegionAvail().x;
    ImVec2 p = ImGui::GetCursorScreenPos();
    const float lh = ImGui::GetTextLineHeight();
    const float headH = celmax159(lh, 18.0f * S);
    const float trackH = 5.0f * S;
    const float hitH = celmax159(20.0f * S, 30.0f);
    ImGui::PushID(id);
    ImGui::InvisibleButton("##celhead159", ImVec2(w, headH));
    ImGui::PopID();
    dl->AddText(ImVec2(p.x, p.y + (headH - lh) * 0.5f),
                (*v > lo + 1e-4f) ? CEL_C_TEXTBR : CEL_C_TEXT, label);
    char buf[64];
    if (fmt && strstr(fmt, "%d") != nullptr)
        snprintf(buf, sizeof(buf), fmt, (int)(*v + ((*v) >= 0 ? 0.5f : -0.5f)));
    else
        snprintf(buf, sizeof(buf), fmt ? fmt : "%.3f", *v);
    ImVec2 vs = ImGui::CalcTextSize(buf);
    dl->AddText(ImVec2(p.x + w - vs.x, p.y + (headH - lh) * 0.5f), CEL_C_TEXTBR, buf);

    ImVec2 sp(p.x, p.y + headH + 2.0f * S);
    ImGui::SetCursorScreenPos(sp);
    ImGui::PushID(id);
    ImGui::InvisibleButton("##celsld159", ImVec2(w, hitH));
    bool held = ImGui::IsItemActive();
    ImGui::PopID();
    if (held && hi > lo)
    {
        float ratio = (ImGui::GetIO().MousePos.x - p.x) / w;
        ratio = celclamp159(ratio, 0.0f, 1.0f);
        *v = lo + ratio * (hi - lo);
    }
    float ty = sp.y + (hitH - trackH) * 0.5f;
    float kpad = 9.0f * S;
    float tl = p.x + kpad, tr = p.x + w - kpad, tw = celmax159(tr - tl, 10.0f);
    dl->AddRectFilled(ImVec2(tl, ty), ImVec2(tr, ty + trackH), CEL_C_TRACK, trackH * 0.5f);
    float ratio = (hi > lo) ? (*v - lo) / (hi - lo) : 0.0f;
    ratio = celclamp159(ratio, 0.0f, 1.0f);
    if (ratio > 0.001f)
    {
        dl->PushClipRect(ImVec2(tl, ty), ImVec2(tl + ratio * tw, ty + trackH), true);
        dl->AddRectFilled(ImVec2(tl, ty), ImVec2(tr, ty + trackH), CEL_C_WHITE, trackH * 0.5f);
        dl->PopClipRect();
    }
    float kw = (held ? 20.7f : 18.0f) * S;
    float kh = (held ? 13.8f : 12.0f) * S;
    float kx = tl + ratio * tw;
    float ky = ty + trackH * 0.5f;
    dl->AddRectFilled(ImVec2(kx - kw * 0.5f, ky - kh * 0.5f), ImVec2(kx + kw * 0.5f, ky + kh * 0.5f),
                      CEL_C_WHITE, 6.0f * S);
    return *v != before;
}
static bool VelSliderInt89(const char* label, int* v, int lo, int hi, const char* fmt = "%d")
{
    if (!v) return false;
    float f = (float)*v;
    bool ch = VelSliderFloat89(label, &f, (float)lo, (float)hi, fmt ? fmt : "%d");
    int nv = (int)lroundf(f);
    if (nv < lo) nv = lo;
    if (nv > hi) nv = hi;
    if (nv != *v) { *v = nv; ch = true; }
    return ch;
}

static void VelCardBegin89(const char* name)
{
    // [cam159] celerity section box: 25/25/25 fill, 42 border, 9u radius,
    // centred bold title on top.
    float S = g_celScale157;
    ImGui::PushID(name);
    ImGui::PushStyleColor(ImGuiCol_ChildBg, ImVec4(25.0f / 255.0f, 25.0f / 255.0f, 25.0f / 255.0f, 1.0f));
    ImGui::PushStyleColor(ImGuiCol_Border, ImVec4(42.0f / 255.0f, 42.0f / 255.0f, 42.0f / 255.0f, 1.0f));
    ImGui::PushStyleVar(ImGuiStyleVar_ChildRounding, 9.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_ChildBorderSize, 1.0f);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(12.0f * S, 10.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(8.0f * S, 6.0f * S));
    ImGui::BeginChild(name, ImVec2(0.0f, 0.0f),
                      ImGuiChildFlags_AutoResizeY | ImGuiChildFlags_AlwaysUseWindowPadding | ImGuiChildFlags_Borders);
    ImFont* bf = g_celBold157 ? g_celBold157 : ImGui::GetFont();
    float fs = 15.0f * S;
    ImVec2 cw = ImGui::GetContentRegionAvail();
    ImVec2 cp = ImGui::GetCursorScreenPos();
    if (bf)
    {
        ImVec2 ts = bf->CalcTextSizeA(fs, FLT_MAX, 0.0f, name);
        ImGui::GetWindowDrawList()->AddText(bf, fs, ImVec2(cp.x + (cw.x - ts.x) * 0.5f, cp.y), CEL_C_TEXTBR, name);
        ImGui::Dummy(ImVec2(cw.x, ts.y + 3.0f * S));
    }
}
static void VelCardEnd89()
{
    ImGui::EndChild();
    ImGui::PopStyleVar(4);
    ImGui::PopStyleColor(2);
    ImGui::PopID();
    ImGui::Dummy(ImVec2(0.0f, 6.0f * g_celScale157));
}

// Rail icons drawn with primitives (Velocity uses bitmap icons; these are
// line-art equivalents in the same weight).
static void VelIcon89(int page89, ImVec2 c, float s, ImU32 col)
{
    ImDrawList* dl = ImGui::GetWindowDrawList();
    float lw = 1.6f * s;
    const float PI89 = 3.14159265f;
    switch (page89)
    {
        case 0: // esp: eye
            dl->PathArcTo(c, 9.0f * s, PI89, PI89 * 2.0f, 12);
            dl->PathArcTo(c, 9.0f * s, 0.0f, PI89, 12);
            dl->PathStroke(col, ImDrawFlags_Closed, lw);
            dl->AddCircleFilled(c, 3.2f * s, col);
            break;
        case 1: // weapon: crosshair
            dl->AddCircle(c, 7.5f * s, col, 0, lw);
            dl->AddLine(ImVec2(c.x - 11.5f * s, c.y), ImVec2(c.x - 4.5f * s, c.y), col, lw);
            dl->AddLine(ImVec2(c.x + 4.5f * s, c.y), ImVec2(c.x + 11.5f * s, c.y), col, lw);
            dl->AddLine(ImVec2(c.x, c.y - 11.5f * s), ImVec2(c.x, c.y - 4.5f * s), col, lw);
            dl->AddLine(ImVec2(c.x, c.y + 4.5f * s), ImVec2(c.x, c.y + 11.5f * s), col, lw);
            break;
        case 2: // game: 2x2 grid
            for (int gy = 0; gy < 2; gy++)
                for (int gx = 0; gx < 2; gx++)
                {
                    ImVec2 mn(c.x + (gx ? 1.3f : -7.8f) * s, c.y + (gy ? 1.3f : -7.8f) * s);
                    dl->AddRectFilled(mn, ImVec2(mn.x + 6.5f * s, mn.y + 6.5f * s), col, 1.8f * s);
                }
            break;
        case 3: // player: head + shoulders
            dl->AddCircleFilled(ImVec2(c.x, c.y - 4.8f * s), 3.6f * s, col);
            dl->PathArcTo(ImVec2(c.x, c.y + 7.0f * s), 6.8f * s, PI89 * 1.18f, PI89 * 1.82f, 10);
            dl->PathStroke(col, 0, lw);
            break;
        case 4: // enemy: target
            dl->AddCircle(c, 9.0f * s, col, 0, lw);
            dl->AddCircle(c, 4.6f * s, col, 0, lw);
            dl->AddCircleFilled(c, 1.8f * s, col);
            break;
        case 5: // car [repack119]
            dl->AddRectFilled(ImVec2(c.x - 11.0f * s, c.y + 0.5f * s), ImVec2(c.x + 11.0f * s, c.y + 5.5f * s), col, 2.5f * s);
            dl->AddRectFilled(ImVec2(c.x - 6.5f * s, c.y - 4.5f * s), ImVec2(c.x + 4.5f * s, c.y + 0.5f * s), col, 2.0f * s);
            dl->AddRectFilled(ImVec2(c.x - 4.5f * s, c.y - 3.2f * s), ImVec2(c.x - 0.5f * s, c.y - 0.6f * s), g_velDark89, 1.0f * s);
            dl->AddRectFilled(ImVec2(c.x + 1.0f * s, c.y - 3.2f * s), ImVec2(c.x + 3.6f * s, c.y - 0.6f * s), g_velDark89, 1.0f * s);
            dl->AddCircleFilled(ImVec2(c.x - 6.5f * s, c.y + 5.5f * s), 2.6f * s, col);
            dl->AddCircleFilled(ImVec2(c.x + 6.5f * s, c.y + 5.5f * s), 2.6f * s, col);
            dl->AddCircleFilled(ImVec2(c.x - 6.5f * s, c.y + 5.5f * s), 1.1f * s, g_velDark89);
            dl->AddCircleFilled(ImVec2(c.x + 6.5f * s, c.y + 5.5f * s), 1.1f * s, g_velDark89);
            break;
        case 6: // premium: padlock [cam141]
            dl->AddRect(ImVec2(c.x - 8.0f * s, c.y - 1.0f * s), ImVec2(c.x + 8.0f * s, c.y + 10.0f * s), col, 2.0f * s, 0, lw);
            dl->PathArcTo(ImVec2(c.x, c.y - 1.0f * s), 5.2f * s, PI89, PI89 * 2.0f, 10);
            dl->PathStroke(col, 0, lw);
            dl->AddCircleFilled(ImVec2(c.x, c.y + 4.5f * s), 1.8f * s, col);
            break;
        default: // log: lines with dots
            for (int i = 0; i < 3; i++)
            {
                float ly = c.y + (float)(i - 1) * 5.5f * s;
                dl->AddCircleFilled(ImVec2(c.x - 7.5f * s, ly), 1.7f * s, col);
                dl->AddLine(ImVec2(c.x - 3.5f * s, ly), ImVec2(c.x + (i == 1 ? 4.5f : 8.5f) * s, ly), col, lw);
            }
            break;
    }
}

// Velocity-style watermark adapted to OctoHook: glass pill top-right,
// accent brand segment + value pills (fps / players / clock).
static void VelWatermark89()
{
    ImGuiIO& io = ImGui::GetIO();
    if (io.DisplaySize.x < 100.0f || io.DisplaySize.y < 100.0f)
        return;
    float D = g_velS89;
    float dt = io.DeltaTime;
    // [repack101] real FPS: count presented frames over a 0.5 s window by
    // monotonic clock (io.DeltaTime from this backend is unreliable/stale,
    // which made the old counter hover near its initial 60).
    static float s_fps89 = 0.0f;
    static int s_frames89 = 0;
    static struct timespec s_winStart89 = {0, 0};
    static struct timespec s_prevFrame89 = {0, 0};
    {
        struct timespec now89;
        clock_gettime(CLOCK_MONOTONIC, &now89);
        if (s_prevFrame89.tv_sec != 0 || s_prevFrame89.tv_nsec != 0)
        {
            float fdt = (float)((now89.tv_sec - s_prevFrame89.tv_sec) + (now89.tv_nsec - s_prevFrame89.tv_nsec) * 1e-9);
            if (fdt > 0.0001f && fdt < 0.25f) dt = fdt; // for width smoothing below
        }
        s_prevFrame89 = now89;
        if (s_winStart89.tv_sec == 0 && s_winStart89.tv_nsec == 0) s_winStart89 = now89;
        s_frames89++;
        double el89 = (double)(now89.tv_sec - s_winStart89.tv_sec) + (now89.tv_nsec - s_winStart89.tv_nsec) * 1e-9;
        if (el89 >= 0.5)
        {
            float inst89 = (float)(s_frames89 / el89);
            s_fps89 = (s_fps89 <= 0.0f) ? inst89 : s_fps89 * 0.5f + inst89 * 0.5f;
            s_frames89 = 0;
            s_winStart89 = now89;
        }
    }
    char fpsBuf[32];
    if (s_fps89 > 0.0f) snprintf(fpsBuf, sizeof(fpsBuf), "%d", (int)(s_fps89 + 0.5f));
    else snprintf(fpsBuf, sizeof(fpsBuf), "--");
    char plBuf[32];
    snprintf(plBuf, sizeof(plBuf), "%d", (int)s_PlayersList.size() + 1);
    char timeBuf[16] = "";
    {
        std::time_t now89 = std::time(nullptr);
        std::tm lt89 {};
        localtime_r(&now89, &lt89);
        std::strftime(timeBuf, sizeof(timeBuf), "%H:%M", &lt89);
    }
    auto textW89 = [](const char* t) { return ImGui::CalcTextSize(t).x; };
    const char* brand89 = "octohook";
    float brandW = textW89(brand89) + 28.0f * D;
    float th = ImGui::GetTextLineHeight();
    float h = fmaxf(24.0f * D, th + 10.0f * D);
    const char* plan141 = (g_prem141 || g_tool152) ? "PREMIUM" : "FREE"; // [cam141][cam152]
    const char* pillVals[4] = {plan141, fpsBuf, plBuf, timeBuf};
    const char* pillUnits[4] = {"", " fps", " players", ""};
    float total = brandW + 4.0f * D;
    float pillWs[4];
    for (int i = 0; i < 4; i++)
    {
        pillWs[i] = textW89(pillVals[i]) + textW89(pillUnits[i]) + 16.0f * D;
        total += pillWs[i] + 2.0f * D;
    }
    static float s_wmW89 = 0.0f;
    if (s_wmW89 <= 0.5f)
        s_wmW89 = total;
    else
    {
        float k89 = 8.0f * ((dt > 0.0001f && dt < 0.25f) ? dt : 0.016f);
        if (k89 > 1.0f) k89 = 1.0f;
        s_wmW89 += (total - s_wmW89) * k89;
    }
    float wx = io.DisplaySize.x - s_wmW89 - 10.0f * D;
    float wy = 10.0f * D;
    ImDrawList* fg = ImGui::GetForegroundDrawList();
    ImVec2 mn(wx, wy), mx(wx + s_wmW89, wy + h);
    fg->AddRectFilled(mn, mx, VelAlpha89(g_velElev89, 235), 8.0f * D);
    fg->AddRect(mn, mx, VelAlpha89(g_velAccent89, 45), 8.0f * D, 0, 1.0f);
    fg->AddRectFilled(ImVec2(mn.x + 2.0f * D, mn.y + 2.0f * D), ImVec2(mn.x + 2.0f * D + brandW, mn.y + h - 2.0f * D), g_velAccent89, 6.0f * D);
    fg->AddText(ImVec2(mn.x + 2.0f * D + 10.0f * D, mn.y + (h - th) * 0.5f), g_velDark89, brand89);
    float px = mn.x + 2.0f * D + brandW + 2.0f * D;
    ImU32 mut89 = IM_COL32(140, 145, 165, 255);
    for (int i = 0; i < 4; i++)
    {
        fg->AddRectFilled(ImVec2(px, mn.y + 2.0f * D), ImVec2(px + pillWs[i], mn.y + h - 2.0f * D), VelAlpha89(g_velDark89, 185), 6.0f * D);
        float vx = px + 8.0f * D;
        fg->AddText(ImVec2(vx, mn.y + (h - th) * 0.5f), g_velAccent89, pillVals[i]);
        vx += textW89(pillVals[i]);
        if (pillUnits[i][0])
            fg->AddText(ImVec2(vx, mn.y + (h - th) * 0.5f), mut89, pillUnits[i]);
        px += pillWs[i] + 2.0f * D;
    }
}


// =====================================================================
// [cam141] Premium licensing. A key dialog is shown before the menu; the key
// is verified by the Vercel service (octohook-keys) over HTTPS through JNI
// HttpURLConnection. Activated key + expiry are cached on disk so the mod keeps
// working offline until the term ends.
// =====================================================================

static JNIEnv* OctoMusicEnv();  // defined further down
static void _Prem141Save();
static void _Prem141StartActivate();

static std::string _Prem141Device()
{
    JNIEnv* env = OctoMusicEnv();
    std::string man, mod;
    if (env)
    {
        jclass cB = env->FindClass("android/os/Build");
        if (!cB) { if (env->ExceptionCheck()) env->ExceptionClear(); }
        else
        {
            auto get = [&](const char* f) -> std::string {
                jfieldID id = env->GetStaticFieldID(cB, f, "Ljava/lang/String;");
                if (!id) { env->ExceptionClear(); return std::string(); }
                jstring js = (jstring)env->GetStaticObjectField(cB, id);
                if (!js) { env->ExceptionClear(); return std::string(); }
                const char* c = env->GetStringUTFChars(js, nullptr);
                std::string r = c ? c : "";
                if (c) env->ReleaseStringUTFChars(js, c);
                env->DeleteLocalRef(js);
                return r;
            };
            man = get("MANUFACTURER");
            mod = get("MODEL");
            env->DeleteLocalRef(cB);
            if (env->ExceptionCheck()) env->ExceptionClear();
        }
    }
    std::string r = man + (man.empty() || mod.empty() ? "" : " ") + mod;
    if (r.empty()) r = "Android device";
    for (auto& ch : r) if (ch == '"' || ch == '\\') ch = ' ';
    return r;
}

static std::string _Prem141Http(const std::string& url, const std::string& body)
{
    std::string out;
    JNIEnv* env = OctoMusicEnv();
    if (!env) { LOGE("[Prem141] no JNIEnv"); return out; }
    jclass cUrl = env->FindClass("java/net/URL");
    if (!cUrl) { env->ExceptionClear(); return out; }
    jmethodID mCtor = env->GetMethodID(cUrl, "<init>", "(Ljava/lang/String;)V");
    jmethodID mOpen = env->GetMethodID(cUrl, "openConnection", "()Ljava/net/URLConnection;");
    jstring surl = env->NewStringUTF(url.c_str());
    jobject u = (mCtor && surl) ? env->NewObject(cUrl, mCtor, surl) : nullptr;
    jobject conn = (u && mOpen) ? env->CallObjectMethod(u, mOpen) : nullptr;
    env->DeleteLocalRef(cUrl);
    if (!conn || env->ExceptionCheck()) { env->ExceptionClear(); LOGE("[Prem141] openConnection failed"); return out; }

    jclass cHttp = env->FindClass("java/net/HttpURLConnection");
    if (!cHttp) { env->ExceptionClear(); return out; }
    jmethodID mMethod = env->GetMethodID(cHttp, "setRequestMethod", "(Ljava/lang/String;)V");
    jmethodID mDoOut = env->GetMethodID(cHttp, "setDoOutput", "(Z)V");
    jmethodID mCTO = env->GetMethodID(cHttp, "setConnectTimeout", "(I)V");
    jmethodID mRTO = env->GetMethodID(cHttp, "setReadTimeout", "(I)V");
    jmethodID mProp = env->GetMethodID(cHttp, "setRequestProperty", "(Ljava/lang/String;Ljava/lang/String;)V");
    jmethodID mGetOut = env->GetMethodID(cHttp, "getOutputStream", "()Ljava/io/OutputStream;");
    jmethodID mGetIn = env->GetMethodID(cHttp, "getInputStream", "()Ljava/io/InputStream;");
    env->CallVoidMethod(conn, mMethod, env->NewStringUTF("POST"));
    env->CallVoidMethod(conn, mDoOut, (jboolean)JNI_TRUE);
    env->CallVoidMethod(conn, mCTO, (jint)9000);
    env->CallVoidMethod(conn, mRTO, (jint)9000);
    env->CallVoidMethod(conn, mProp, env->NewStringUTF("Content-Type"), env->NewStringUTF("application/json"));
    env->DeleteLocalRef(cHttp);
    if (env->ExceptionCheck()) { env->ExceptionClear(); LOGE("[Prem141] request setup threw"); return out; }

    jobject os = env->CallObjectMethod(conn, mGetOut);
    if (os && !env->ExceptionCheck())
    {
        jclass cOut = env->FindClass("java/io/OutputStream");
        jmethodID mWrite = cOut ? env->GetMethodID(cOut, "write", "([B)V") : nullptr;
        jmethodID mFlush = cOut ? env->GetMethodID(cOut, "flush", "()V") : nullptr;
        jmethodID mClose = cOut ? env->GetMethodID(cOut, "close", "()V") : nullptr;
        if (mWrite)
        {
            jbyteArray ba = env->NewByteArray((jsize)body.size());
            env->SetByteArrayRegion(ba, 0, (jsize)body.size(), (const jbyte*)body.data());
            env->CallVoidMethod(os, mWrite, ba);
            if (mFlush) env->CallVoidMethod(os, mFlush);
            if (mClose) env->CallVoidMethod(os, mClose);
            env->DeleteLocalRef(ba);
        }
        if (cOut) env->DeleteLocalRef(cOut);
        env->DeleteLocalRef(os);
    }
    if (env->ExceptionCheck()) env->ExceptionClear();

    jobject is = env->CallObjectMethod(conn, mGetIn);
    if (is && !env->ExceptionCheck())
    {
        jclass cIn = env->FindClass("java/io/InputStream");
        jmethodID mRead = cIn ? env->GetMethodID(cIn, "read", "([B)I") : nullptr;
        if (mRead)
        {
            jbyteArray buf = env->NewByteArray(2048);
            char tmp[2048];
            int guard = 0;
            while (guard++ < 8)
            {
                jint n = env->CallIntMethod(is, mRead, buf);
                if (env->ExceptionCheck()) { env->ExceptionClear(); break; }
                if (n <= 0) break;
                env->GetByteArrayRegion(buf, 0, n, (jbyte*)tmp);
                out.append(tmp, (size_t)n);
            }
            env->DeleteLocalRef(buf);
        }
        if (cIn) env->DeleteLocalRef(cIn);
        env->DeleteLocalRef(is);
    }
    else if (env->ExceptionCheck()) { env->ExceptionClear(); LOGE("[Prem141] getInputStream threw"); }
    if (conn) env->DeleteLocalRef(conn);
    LOGI("[Prem141] http -> %zu bytes: %s", out.size(), out.substr(0, 160).c_str());
    return out;
}

static bool _Prem141Parse(const std::string& resp, int* days, std::string* reason)
{
    if (resp.find("\"ok\":true") == std::string::npos)
    {
        size_t p = resp.find("\"reason\":\"");
        if (p != std::string::npos)
        {
            size_t q = resp.find('"', p + 10);
            *reason = resp.substr(p + 10, q == std::string::npos ? 32 : q - p - 10);
        }
        else *reason = resp.empty() ? "no_internet" : "bad_response";
        return false;
    }
    size_t p = resp.find("\"daysLeft\":");
    if (p != std::string::npos) *days = atoi(resp.c_str() + p + 11);
    return true;
}

static void _Prem141Save()
{
    mkdir("/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook", 0775);
    FILE* f = fopen(kPremCfg141, "w");
    if (!f) { LOGI("[Prem141] cfg save failed"); return; }
    fprintf(f, "key=%s\nexp=%lld\ndays=%d\n", g_premKey141, (long long)g_premExp141, g_premDays141);
    fclose(f);
}

static void _Prem141Load()
{
    FILE* f = fopen(kPremCfg141, "r");
    if (!f) return;
    char line[256];
    long long exp = 0; int days = 0; char key[64] = {0};
    while (fgets(line, sizeof(line), f))
    {
        if (!strncmp(line, "key=", 4)) sscanf(line + 4, "%63s", key);
        else if (!strncmp(line, "exp=", 4)) exp = atoll(line + 4);
        else if (!strncmp(line, "days=", 5)) days = atoi(line + 5);
    }
    fclose(f);
    if (key[0]) snprintf(g_premKey141, sizeof(g_premKey141), "%s", key);
    g_premExp141 = exp;
    g_premDays141 = days;
    long long now = (long long)time(nullptr) * 1000LL;
    if (exp > now)
    {
        g_prem141 = true;
        g_premDays141 = (int)((exp - now) / 86400000LL);
        LOGI("[Prem141] cached premium, %d days left", g_premDays141);
    }
    else if (key[0])
        LOGI("[Prem141] cached key expired (%s)", key);
}

static void _Prem141Worker(std::string key)
{
    std::string dev = _Prem141Device();
    std::string body = "{\"key\":\"" + key + "\",\"device\":\"" + dev + "\"}";
    std::string resp = _Prem141Http(kPremApi141, body);
    int days = 0; std::string reason;
    if (_Prem141Parse(resp, &days, &reason))
    {
        g_premDays141 = days;
        g_premExp141 = (long long)time(nullptr) * 1000LL + (long long)days * 86400000LL;
        g_prem141 = true;
        g_premNoKey141 = false;
        g_premState141 = 3;
        snprintf(g_premMsg141, sizeof(g_premMsg141), "premium active: %d days", days);
        _Prem141Save();
        LOGI("[Prem141] activated '%s' days=%d device=%s", key.c_str(), days, dev.c_str());
    }
    else
    {
        g_premState141 = 2;
        snprintf(g_premMsg141, sizeof(g_premMsg141), "failed: %s", reason.c_str());
        LOGI("[Prem141] activation failed: %s", reason.c_str());
    }
}

static void _Prem141StartActivate()
{
    if (!g_premInit141) { g_premInit141 = true; _Prem141Load(); }
    std::string key(g_premKey141);
    while (!key.empty() && (key.back() == ' ' || key.back() == '\n')) key.pop_back();
    if (key.empty())
    {
        g_premState141 = 2;
        snprintf(g_premMsg141, sizeof(g_premMsg141), "enter a key");
        return;
    }
    g_premState141 = 1;
    snprintf(g_premMsg141, sizeof(g_premMsg141), "activating...");
    std::thread([key]() { _Prem141Worker(key); }).detach();
}

static jobject OctoMusicActivity(JNIEnv* env); // defined further down

// [cam142] clipboard paste for the key field (Android ClipboardManager via JNI)
static std::string _Prem142Clipboard()
{
    std::string out;
    JNIEnv* env = OctoMusicEnv();
    if (!env) return out;
    jobject act = nullptr;
    {
        // OctoMusicActivity returns a cached global ref to the Unity activity
        act = OctoMusicActivity(env);
    }
    if (!act) { LOGI("[Prem142] no activity for clipboard"); return out; }

    jclass cCtx = env->FindClass("android/content/Context");
    jmethodID mGetSvc = cCtx ? env->GetMethodID(cCtx, "getSystemService", "(Ljava/lang/String;)Ljava/lang/Object;") : nullptr;
    jobject cm = mGetSvc ? env->CallObjectMethod(act, mGetSvc, env->NewStringUTF("clipboard")) : nullptr;
    if (cCtx) env->DeleteLocalRef(cCtx);
    if (!cm || env->ExceptionCheck()) { env->ExceptionClear(); LOGE("[Prem142] ClipboardManager unavailable"); return out; }

    jclass cCM = env->FindClass("android/content/ClipboardManager");
    jmethodID mGetClip = cCM ? env->GetMethodID(cCM, "getPrimaryClip", "()Landroid/content/ClipData;") : nullptr;
    jobject clip = mGetClip ? env->CallObjectMethod(cm, mGetClip) : nullptr;
    if (cCM) env->DeleteLocalRef(cCM);
    if (!clip || env->ExceptionCheck()) { env->ExceptionClear(); LOGI("[Prem142] clipboard empty"); return out; }

    jclass cClip = env->FindClass("android/content/ClipData");
    jmethodID mCount = cClip ? env->GetMethodID(cClip, "getItemCount", "()I") : nullptr;
    jmethodID mAt = cClip ? env->GetMethodID(cClip, "getItemAt", "(I)Landroid/content/ClipData$Item;") : nullptr;
    int cnt = (mCount) ? env->CallIntMethod(clip, mCount) : 0;
    if (env->ExceptionCheck()) { env->ExceptionClear(); cnt = 0; }

    jclass cItem = env->FindClass("android/content/ClipData$Item");
    jmethodID mCoerce = cItem ? env->GetMethodID(cItem, "coerceToText", "(Landroid/content/Context;)Ljava/lang/CharSequence;") : nullptr;
    jclass cSeq = env->FindClass("java/lang/CharSequence");
    jmethodID mStr = cSeq ? env->GetMethodID(cSeq, "toString", "()Ljava/lang/String;") : nullptr;

    for (int k = 0; k < cnt && out.empty(); k++)
    {
        jobject item = mAt ? env->CallObjectMethod(clip, mAt, (jint)k) : nullptr;
        if (!item || env->ExceptionCheck()) { env->ExceptionClear(); continue; }
        jobject seq = mCoerce ? env->CallObjectMethod(item, mCoerce, act) : nullptr;
        if (seq && mStr && !env->ExceptionCheck())
        {
            jstring js = (jstring)env->CallObjectMethod(seq, mStr);
            if (js && !env->ExceptionCheck())
            {
                const char* c = env->GetStringUTFChars(js, nullptr);
                if (c) { out = c; env->ReleaseStringUTFChars(js, c); }
                env->DeleteLocalRef(js);
            }
            env->DeleteLocalRef(seq);
        }
        else if (env->ExceptionCheck()) env->ExceptionClear();
        env->DeleteLocalRef(item);
    }
    if (cClip) env->DeleteLocalRef(cClip);
    if (cItem) env->DeleteLocalRef(cItem);
    if (cSeq) env->DeleteLocalRef(cSeq);
    env->DeleteLocalRef(clip);
    env->DeleteLocalRef(cm);
    if (env->ExceptionCheck()) env->ExceptionClear();
    LOGI("[Prem142] clipboard text len=%zu", out.size());
    return out;
}

// [cam142] keys look like OCTO-XXXX-XXXX-XXXX: normalise whatever we pasted
static bool _Prem142ApplyClipboard()
{
    std::string raw = _Prem142Clipboard();
    if (raw.empty()) { snprintf(g_premMsg141, sizeof(g_premMsg141), "clipboard is empty"); g_premState141 = 2; return false; }
    std::string key;
    for (char c : raw)
    {
        if (c >= 'a' && c <= 'z') key += (char)(c - 32);
        else if ((c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '-') key += c;
        else if (c == ' ' || c == '\n' || c == '\r' || c == '\t') continue;
        if (key.size() >= 40) break;
    }
    if (key.empty()) { snprintf(g_premMsg141, sizeof(g_premMsg141), "no key found in clipboard"); g_premState141 = 2; return false; }
    snprintf(g_premKey141, sizeof(g_premKey141), "%s", key.c_str());
    g_premState141 = 0;
    snprintf(g_premMsg141, sizeof(g_premMsg141), "pasted");
    LOGI("[Prem142] pasted key=%s", g_premKey141);
    return true;
}

// [cam142] key window drawn in the same Velocity glass style as the main menu
static void VelKeyDialog141()
{
    if (!g_premInit141) { g_premInit141 = true; _Prem141Load(); }
    ImGuiIO& io = ImGui::GetIO();
    float S = g_velS89;
    const float w = 380.0f * S, h = 232.0f * S;

    ImGui::SetNextWindowPos(ImVec2(io.DisplaySize.x * 0.5f, io.DisplaySize.y * 0.5f), ImGuiCond_Always, ImVec2(0.5f, 0.5f));
    ImGui::SetNextWindowSize(ImVec2(w, h), ImGuiCond_Always);

    ImGui::PushStyleVar(ImGuiStyleVar_WindowRounding, 12.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_FrameRounding, 6.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowBorderSize, 0.0f);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(0.0f, 0.0f));
    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(8.0f * S, 8.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(8.0f * S, 5.0f * S));
    ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0, 0, 0, 0));
    ImGui::PushStyleColor(ImGuiCol_Text, ImGui::GetColorU32(g_velText89));
    ImGui::PushStyleColor(ImGuiCol_TextDisabled, ImGui::GetColorU32(g_velDim89));
    ImGui::PushStyleColor(ImGuiCol_Border, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 40)));
    ImGui::PushStyleColor(ImGuiCol_FrameBg, ImGui::GetColorU32(g_velCardBg89));
    ImGui::PushStyleColor(ImGuiCol_FrameBgHovered, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 27)));
    ImGui::PushStyleColor(ImGuiCol_FrameBgActive, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 41)));
    ImGui::PushStyleColor(ImGuiCol_Button, ImGui::GetColorU32(g_velCardBg89));
    ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 32)));
    ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 65)));
    ImGui::PushStyleColor(ImGuiCol_CheckMark, ImGui::GetColorU32(g_velAccent89));
    ImGui::PushStyleColor(ImGuiCol_SliderGrab, ImGui::GetColorU32(g_velAccent89));

    ImGui::Begin("##octokey141", nullptr,
                 ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoSavedSettings |
                 ImGuiWindowFlags_NoMove | ImGuiWindowFlags_NoResize | ImGuiWindowFlags_NoScrollWithMouse);
    ImGui::SetWindowFontScale(S * 0.5f);

    ImVec2 p = ImGui::GetWindowPos();
    ImDrawList* dl = ImGui::GetWindowDrawList();
    dl->AddRectFilled(p, ImVec2(p.x + w, p.y + h), g_velElev89, 12.0f * S);
    dl->AddRect(p, ImVec2(p.x + w, p.y + h), VelAlpha89(g_velAccent89, 55), 12.0f * S, 0, 1.5f * S);
    // brand block, same accent pill as the watermark
    dl->AddRectFilled(ImVec2(p.x + 14.0f * S, p.y + 14.0f * S), ImVec2(p.x + 14.0f * S + 4.0f * S, p.y + 34.0f * S), g_velAccent89, 2.0f * S);
    dl->AddText(ImVec2(p.x + 24.0f * S, p.y + 15.0f * S), g_velAccent89, "octohook");
    dl->AddText(ImVec2(p.x + 24.0f * S + ImGui::CalcTextSize("octohook").x + 8.0f * S, p.y + 15.0f * S), g_velDim89, "premium key");
    dl->AddLine(ImVec2(p.x + 14.0f * S, p.y + 44.0f * S), ImVec2(p.x + w - 14.0f * S, p.y + 44.0f * S), VelAlpha89(g_velAccent89, 30), 1.0f * S);

    ImGui::SetCursorPos(ImVec2(14.0f * S, 58.0f * S));
    ImGui::TextUnformatted("enter your key or paste it");
    ImGui::SetCursorPos(ImVec2(14.0f * S, 82.0f * S));
    ImGui::PushItemWidth(w - 28.0f * S);
    ImGui::InputText("##premkey141", g_premKey141, sizeof(g_premKey141));
    ImGui::PopItemWidth();

    ImGui::SetCursorPos(ImVec2(14.0f * S, 126.0f * S));
    ImGui::BeginGroup();
    if (ImGui::Button("Activate", ImVec2(104.0f * S, 0.0f))) _Prem141StartActivate();
    ImGui::SameLine();
    if (ImGui::Button("Paste", ImVec2(84.0f * S, 0.0f))) _Prem142ApplyClipboard(); // [cam142]
    ImGui::SameLine();
    if (ImGui::Button("No key", ImVec2(84.0f * S, 0.0f))) { g_premNoKey141 = true; g_premState141 = 0; }
    ImGui::EndGroup();

    ImGui::SetCursorPos(ImVec2(14.0f * S, 168.0f * S));
    if (g_premState141 == 1)
        ImGui::TextDisabled("activating...");
    else if (g_premState141 == 2)
        ImGui::TextColored(ImVec4(1.0f, 0.48f, 0.45f, 1.0f), "%s", g_premMsg141);
    else if (g_premState141 == 3)
        ImGui::TextColored(ImVec4(0.49f, 0.91f, 0.53f, 1.0f), "%s", g_premMsg141);
    else
        ImGui::TextDisabled("free build: press \"No key\"");

    ImGui::End();
    ImGui::PopStyleColor(12);
    ImGui::PopStyleVar(6);
}

static void MenuWeapon()
{
    VelCardBegin89("Weapon");
    if (ImGui::BeginCombo("Weapon selector", s_SelectedWeaponName.c_str()))
    {
        for (auto const& [name, id] : s_WeaponMap)
        {
            const bool is_selected = (s_SelectedWeaponName == name);
            if (ImGui::Selectable(name.c_str(), is_selected))
            {
                s_SelectedWeaponName = name;
                s_SelectedWeaponID = id;

                // NOTE: in 1.9.66 the PlayerCanvas Instance getter has an obfuscated
                // name and cannot be found by name -- call it by RVA instead.
                auto instance = (Il2CppObject*)((uintptr_t(*)(void))(libaddress + RVA_PlayerCanvas_GetInstance))();
                if (instance != NULL && bl_PlayerCanvas_OnChangeWeapon != NULL)
                {
                    ((void (*)(Il2CppObject*, int))(bl_PlayerCanvas_OnChangeWeapon->methodPointer))(instance, id);
                    // invoke<Il2CppObject*>(bl_PlayerCanvas_OnChangeWeapon, instance, il2cpp_value_box(Int32, &s_SelectedWeaponID));
                }
            }

            if (is_selected)
            {
                ImGui::SetItemDefaultFocus();
            }
        }
        ImGui::EndCombo();
    }
    VelCardEnd89();

    VelCardBegin89("Explosions");
    if (ImGui::TreeNode("Send explosion"))
    {
        auto& explosion = s_WeaponExplossionSettingsList[0];
        ImGui::PushID(&explosion);
        if (ImGui::TreeNode(explosion.name.c_str()))
        {
            VelSliderFloat89("Force", &explosion.force.X, explosion.force.Y, explosion.force.Z);
            VelSliderFloat89("Radius", &explosion.radius.X, explosion.radius.Y, explosion.radius.Z);

            float percentage = explosion.damage.X * 50.0f;
            if (VelSliderFloat89("Damage", &percentage, 0.0f, 100.0f, "%.0f%%"))
                explosion.damage.X = percentage / 50.0f;

            ImGui::TreePop();
        }
        ImGui::TreePop();
        ImGui::PopID();
    }

    if (ImGui::TreeNode("Receive explosion"))
    {
        auto& explosion = s_WeaponExplossionSettingsList[1];
        ImGui::PushID(&explosion);
        if (ImGui::TreeNode(explosion.name.c_str()))
        {
            VelSliderFloat89("Force", &explosion.force.X, explosion.force.Y, explosion.force.Z);
            VelSliderFloat89("Radius", &explosion.radius.X, explosion.radius.Y, explosion.radius.Z);

            float percentage = explosion.damage.X * 50.0f;
            if (VelSliderFloat89("Damage", &percentage, 0.0f, 100.0f, "%.0f%%"))
                explosion.damage.X = percentage / 50.0f;
            ImGui::TreePop();
        }
        ImGui::TreePop();
        ImGui::PopID();
    }
    VelCardEnd89();
    VelCardBegin89("Mods");

    VelToggle89("Infinity bullet", &Menu.Weapon.bInfinityBullet);
    VelToggle89("Firerate", &Menu.Weapon.bFireRate);
    VelToggle89("Hit Kill v4", &Menu.Weapon.bHitKill);
    VelToggle89("Damage (WeaponData)", &Menu.Weapon.bDamage);
    VelSliderInt89("Damage value", &Menu.Weapon.damage, 1, 10000);
    VelCardEnd89();
    VelCardBegin89("Aimbot");

    VelToggle89("Aim Bot", &Menu.Weapon.bAimBot);

    VelSliderFloat89("Fov", &Menu.Weapon.fov, 0.0f, 1.0f);
    VelSliderFloat89("Fov Missile", &Menu.Weapon.fovMissile, 0.0f, 10.0f);
    VelCardEnd89();
}

static const MethodInfo* Room_SetCustomProperties = NULL;

static void SetCurrentRoomHost(uintptr_t player)
{
    // [repack116] ext-style: mutate the LIVE room CustomProperties hashtable
    // ("h" := target's "a" prop) so the game UI sees the new host immediately,
    // then also call Room.SetCustomProperties for the network sync attempt.
    Il2CppObject *room = invoke<Il2CppObject *>(PhotonNetwork_get_CurrentRoom, NULL);
    if (room == NULL) { LOGI("[StealHost116] no current room (join a room first)"); return; }
    if (!player) { LOGI("[StealHost116] no player"); return; }

    Il2CppObject *playerProps116 = *(Il2CppObject **)(player + OFF_PhotonPlayer_CustomProperties);
    Il2CppObject *aVal116 = NULL;
    if (playerProps116 && Hashtable_get_Item && Hashtable_get_Item->methodPointer)
        aVal116 = ((Il2CppObject *(*)(Il2CppObject *, Il2CppObject *, void *))Hashtable_get_Item->methodPointer)(
            playerProps116, (Il2CppObject *)API::il2cpp_string_new("a"), NULL);
    LOGI("[StealHost116] player=%p props=%p a-val=%p", (void *)player, (void *)playerProps116, (void *)aVal116);
    if (!aVal116)
    {
        int actor116 = *(int *)(player + OFF_PhotonPlayer_ActorNumber);
        aVal116 = (Il2CppObject *)API::il2cpp_string_new(std::to_string(actor116).c_str());
        LOGI("[StealHost116] WARNING: prop \"a\" missing, fallback actor=%d as string", actor116);
    }

    Il2CppObject *roomProps116 = *(Il2CppObject **)((uintptr_t)room + OFF_RoomInfo_CustomProperties);
    if (!roomProps116)
    {
        roomProps116 = API::il2cpp_object_new(Hashtable);
        *(Il2CppObject **)((uintptr_t)room + OFF_RoomInfo_CustomProperties) = roomProps116;
        LOGI("[StealHost116] room props were null -> created fresh hashtable");
    }
    if (!roomProps116 || !Hashtable_set_Item) { LOGI("[StealHost116] ABORT roomProps=%p setItem=%p", (void *)roomProps116, (void *)Hashtable_set_Item); return; }

    invoke<Il2CppObject *>(Hashtable_set_Item, roomProps116, (Il2CppObject *)API::il2cpp_string_new("h"), aVal116);

    Il2CppObject *hNow116 = NULL;
    if (Hashtable_get_Item && Hashtable_get_Item->methodPointer)
        hNow116 = ((Il2CppObject *(*)(Il2CppObject *, Il2CppObject *, void *))Hashtable_get_Item->methodPointer)(
            roomProps116, (Il2CppObject *)API::il2cpp_string_new("h"), NULL);
    LOGI("[StealHost116] room=%p roomProps=%p h-after=%p match=%d", (void *)room, (void *)roomProps116, (void *)hNow116, (int)(hNow116 == aVal116));

    auto SetCustomProperties = API::il2cpp_object_get_virtual_method(room, Room_SetCustomProperties);
    if (SetCustomProperties != NULL)
    {
        Il2CppObject *empty116 = nullptr;
        invoke<Il2CppObject *>(SetCustomProperties, room, roomProps116, empty116, empty116);
        LOGI("[StealHost116] Room.SetCustomProperties called (network sync attempt)");
    }
    else
        LOGI("[StealHost116] WARNING Room.SetCustomProperties unresolved - local-only host");
}

static const MethodInfo* BaseManager_OnSpawnPlayer = NULL;

static void CrashGame()
{
    Quaternion rotation = {0.0f, 0.0f, 0.0f, 0.0f};
    Vector3 position = {std::numeric_limits<float>::max(), std::numeric_limits<float>::max(), std::numeric_limits<float>::max()};
    uint8_t group = 0;

    for (int i=0;i<300;i++)
    {
        Il2CppObject* object = ((Il2CppObject*(*)(Il2CppString*, Vector3, Quaternion, uint8_t, Il2CppObject*))(PhotonNetwork_Instantiate->methodPointer))(
                API::il2cpp_string_new("PlayerNetwork4"),
                position,
                rotation,
                group,
                NULL
                );

        invoke<Il2CppObject*>(Object_DestroyImmediate, NULL, object);
    }

    auto PlayerNetwork_Type = invoke<Il2CppObject*>(Type_GetType, NULL, API::il2cpp_string_new((std::string(CLS_PLAYER_NETWORK) + ", Assembly-CSharp").c_str()));
    if (PlayerNetwork_Type != NULL)
    {
        Il2CppArraySize* objects = invoke<Il2CppArraySize*>(Object_FindObjectsOfType, NULL, PlayerNetwork_Type);

        for (size_t i=0;i<objects->max_length;i++)
        {
            Il2CppObject* object = (Il2CppObject*)objects->vector[i];
            if (!((bool(*)(Il2CppObject*))(libaddress + RVA_Object_op_Implicit))(object))
                continue;

            uintptr_t PhotonView = *(uintptr_t*)((uintptr_t)object + OFF_PvCache);
            if (!(*(bool*)(PhotonView + OFF_PhotonView_IsMine)))
                continue;

            invoke<Il2CppObject*>(Object_Destroy, NULL, object);
        }
    }

    auto BaseManager = ((Il2CppObject*(*)(void))(libaddress + RVA_BossManager_GetInstance))();
    if (BaseManager != NULL)
    {
        auto OnSpawnPlayer = API::il2cpp_object_get_virtual_method(BaseManager, BaseManager_OnSpawnPlayer);
        if (OnSpawnPlayer != NULL)
        {
            invoke<Il2CppObject*>(OnSpawnPlayer, BaseManager);
        }
    }
}


void (*CryptoInt3_CryptoInt3)(uintptr_t, int);
void (*CryptoInt_CryptoInt)(uintptr_t, int);
void (*CryptoFloat_CryptoFloat)(uintptr_t, float);
void (*CryptoBool_CryptoBool)(uintptr_t, bool);

static int32_t _SafeListCount(List* list); // defined with the shop helpers below
static bool OctoDumpDecryptedMetadata(std::string& outPath); // defined with the dumper agent below
static void* OctoGetAccountInstance(); // defined in the account diag section below
static std::atomic<bool> g_pendingForceGuest{false}; // repack20: queued on render thread, run on main thread
static std::atomic<bool> g_forceGuestBypass42{false}; // [repack71] token-refresh re-login bypasses pump logged-in skip
static void OctoQueueForceGuest(); // defined in the account diag section below
static void OctoRunPendingForceGuest(const char* where); // [repack68] fwd (main-thread pumps)
static bool OctoPlayFabLoggedIn(); // [repack69] fwd, defined next to IsClientLoggedIn hook
static void _FixConnectWatchdog42(const char* where); // [repack69] fwd, defined after Disconnect guard
static void* OctoReadAccountInstanceStatic(); // [repack73] fwd (account diag section)
static void* g_acctPayloadSrc73 = NULL; // [repack73] last account instance seen with CombinedInfo payload (field+40)
static bool _Acct73_IsFakeNull(void* o); // [repack73] fwd: Object.op_Equality(o, null)
static void* _Acct73_PayloadOf(void* inst); // [repack73] fwd: *(inst+40)
static void _Acct73_Transplant(void* dst, void* src); // [repack73] fwd: copy payload ptr when dst lacks it

static void SetEnableItemInCatalog(uintptr_t bl_CatalogData)
{
    if (!bl_CatalogData)
        return;
    List* m_ItemData = *(List**)(bl_CatalogData + OFF_CatalogData_ItemData);
    if (m_ItemData == NULL)
        return;

    for (int32_t i=0;i<_SafeListCount(m_ItemData);i++)
    {
        uintptr_t SpawnItemData = (uintptr_t)m_ItemData->items->vector[i];
        if (!SpawnItemData)
            continue;

        if (CryptoBool_CryptoBool != NULL)
        {
            CryptoBool_CryptoBool(SpawnItemData + OFF_SpawnItem_CryptoBool1, false);
            CryptoBool_CryptoBool(SpawnItemData + OFF_SpawnItem_CryptoBool2, false);
        }

        if (ObscuredBool_ObscuredBool != NULL)
            ObscuredBool_ObscuredBool(SpawnItemData + OFF_SpawnItem_ObscuredBool, false);
    }
}

static void SetEnableCatalog(uintptr_t catalog)
{
    if (!catalog)
        return;
    List* CatalogList = *(List**)(catalog + OFF_Wrapper_CatalogList);
    if (CatalogList == NULL)
        return;

    for (int32_t i=0;i<_SafeListCount(CatalogList);i++)
    {
        uintptr_t bl_CatalogData = (uintptr_t)CatalogList->items->vector[i];
        if (!bl_CatalogData)
            continue;

        if (CryptoBool_CryptoBool != NULL)
            CryptoBool_CryptoBool(bl_CatalogData + OFF_CatalogData_CheckOnBuy, false);

        SetEnableItemInCatalog(bl_CatalogData);
    }
}

static void UnlockAllCatalogItens()
{
    uintptr_t bl_PlayerCanvas = ((uintptr_t(*)(void))(libaddress + RVA_PlayerCanvas_GetInstance))();
    if (bl_PlayerCanvas)
    {
        uintptr_t m_PropsUI = *(uintptr_t*)(bl_PlayerCanvas + OFF_PlayerCanvas_PropsUI);
        if (m_PropsUI)
        {
            uintptr_t bl_AllCatalogData = *(uintptr_t*)(m_PropsUI + OFF_PropsUI_AllCatalogData);
            if (bl_AllCatalogData)
            {
                SetEnableCatalog(*(uintptr_t*)(bl_AllCatalogData + OFF_AllCatalog_W1));
                SetEnableCatalog(*(uintptr_t*)(bl_AllCatalogData + OFF_AllCatalog_W2));
                SetEnableCatalog(*(uintptr_t*)(bl_AllCatalogData + OFF_AllCatalog_W3));
                SetEnableCatalog(*(uintptr_t*)(bl_AllCatalogData + OFF_AllCatalog_W4));
            }
        }
    }
}

static void UnlockAllShopCategories(uintptr_t instance); // defined below (shop hooks)
static void _OctoKickAll115();   // [repack115] ext KickAllChat, defined below
static void _OctoSpamTick115();  // [repack115] ext AutoSpamChat, defined below
static void _OctoSendChatRPC115(uintptr_t pv115, const char *text115, int target115); // [cam138] fwd
static void _Spam139Burst();       // [cam139] fwd
static void _Spam139RefreshNames(); // [cam140] fwd
static std::vector<std::string> s_ok139;  // [cam140] verified prefab names (UI reads it)
static size_t s_total139 = 0;             // [cam140] how many candidates were found
static void _Spam139Cleanup();   // [cam139] fwd
static void _Ids148Refresh();    // [cam148] fwd (premium page button)
static void _CreateRoom151();     // [cam151] fwd (Room card button)
static void _MenuMain152();
static void _OctoTool152Start();
static void _OctoTool152Tick();
static void _OctoTool152Stop();
static bool _PhIsConn152();
static bool _PhInRoom152();
static void _BotsKill153();
static bool _BotsInit153();
static void _BotsSpawn153(int count, const char *region);
static Vector3 _Spam144FrontOf(uintptr_t pn144, float dist144); // [cam150] fwd
static bool _Spawn147Npc(int16_t id, Vector3 pos, Quaternion rot); // [cam150] fwd
static uintptr_t _OctoPVOfSetup115(uintptr_t setup115);                              // [cam138] fwd
static void _OctoFovTick117();   // [repack117] camera FOV, defined below
static void _OctoFlyTick119();   // [repack119] look-direction fly, defined below
static void _OctoPlatformTick121(); // [repack121] ext Device Spoof, defined below
static void _OctoDeviceIdTick122(); // [repack122] device id prop "a", defined below

static void SetPlayerHashtable(Il2CppObject* player, Il2CppObject* hashtable)
{
    // Player.SetCustomProperties(Hashtable, Hashtable, WebRpcResponseAction), resolved by name in Il2CppLoad
    if (Player_SetCustomProperties != NULL)
        invoke<Il2CppObject*>(Player_SetCustomProperties, player, hashtable, NULL, NULL);
}

// [repack62] BaseManager singleton via its static Instance backing field (@0x0)
static Il2CppObject* GetBaseManagerInstance()
{
    if (g_BaseManagerKlass == NULL) return NULL;
    void* sf = *(void**)((char*)g_BaseManagerKlass + 184); // Il2CppClass.static_fields
    if (sf == NULL) return NULL;
    Il2CppObject* inst = *(Il2CppObject**)sf; // first static field = <Instance>k__BackingField
    if (inst != NULL && *(Il2CppClass**)inst == g_BaseManagerKlass) return inst;
    return NULL;
}

// [repack67] Photon networking client access for real skin sync + destroy
static const MethodInfo* g_mOpSetPropsOfActor = NULL; // LoadBalancingClient.OpSetCustomPropertiesOfActor(int, Hashtable, Hashtable, WebFlags)
static const MethodInfo* g_mPhDestroy = NULL;         // PhotonNetwork.Destroy(GameObject)
static Il2CppClass* g_PhotonNetworkKlass67 = NULL;
static Il2CppObject* GetNetworkingClient67()
{
    if (!g_PhotonNetworkKlass67) return NULL;
    void* sf = *(void**)((char*)g_PhotonNetworkKlass67 + 184); // Il2CppClass.static_fields
    if (!sf) return NULL;
    return *(Il2CppObject**)((char*)sf + 8); // PhotonNetwork.NetworkingClient static @0x8
}

static void SetPlayerSkin(Il2CppObject* player, int16_t skinID)
{
    static std::atomic<int> g_skinLog{0};
    int sn = g_skinLog.fetch_add(1);
    if (sn < 15) LOGI("[Fix42] SetPlayerSkin player=%p skin=%d local=%d", (void*)player, (int)skinID, player ? (int)*(bool*)((uintptr_t)player + OFF_PhotonPlayer_IsLocal) : -1);
    if (!player) return;

    Il2CppObject* hashtable = *(Il2CppObject**)((uintptr_t)player + OFF_PhotonPlayer_CustomProperties);

    invoke<Il2CppObject*>(Hashtable_set_Item, hashtable, API::il2cpp_string_new("pPs"), API::il2cpp_value_box(Int16, &skinID));

    SetPlayerHashtable(player, hashtable);

    // [repack62] skins on OTHER players: the props change locally (server menu
    // shows them) but the in-world model only rebuilds when the game's own
    // BaseManager.OnPlayerPropertiesUpdate handler runs. Fire it manually.
    if (*(bool*)((uintptr_t)player + OFF_PhotonPlayer_IsLocal) == false)
    {
        // [repack67] Player.SetCustomProperties only sends to the server for
        // the LOCAL player (IsLocal gate inside Photon.Realtime.Player), so
        // remote skins stayed local-only. Bypass: direct
        // OpSetCustomPropertiesOfActor(targetActor, props) -- if the server
        // accepts it, everyone (incl. the target) gets the property update
        // and applies the skin through the normal game path.
        if (g_mOpSetPropsOfActor && g_mOpSetPropsOfActor->methodPointer)
        {
            Il2CppObject* lb = GetNetworkingClient67();
            int actorNr = *(int*)((uintptr_t)player + OFF_PhotonPlayer_ActorNumber);
            if (lb && actorNr != 0)
            {
                bool sent = ((bool (*)(Il2CppObject*, int, Il2CppObject*, Il2CppObject*, uint8_t, void*))g_mOpSetPropsOfActor->methodPointer)(lb, actorNr, hashtable, NULL, 0, NULL);
                if (sn < 15) LOGI("[Fix42] SetPlayerSkin: OpSetCustomPropertiesOfActor actor=%d sent=%d", actorNr, sent ? 1 : 0);
            }
            else if (sn < 15) LOGI("[Fix42] SetPlayerSkin: networking client unavailable lb=%p actor=%d", (void*)lb, actorNr);
        }
        // local visual refresh (unchanged from repack62)
        if (g_mOnPlayerProps != NULL && g_mOnPlayerProps->methodPointer != NULL)
        {
            Il2CppObject* bm = GetBaseManagerInstance();
            if (bm != NULL)
            {
                ((void (*)(Il2CppObject*, Il2CppObject*, Il2CppObject*, void*))g_mOnPlayerProps->methodPointer)(bm, player, hashtable, NULL);
                LOGI("[Fix42] SetPlayerSkin: OnPlayerPropertiesUpdate fired player=%p skin=%d", (void*)player, (int)skinID);
            }
            else if (sn < 15)
                LOGI("[Fix42] SetPlayerSkin: BaseManager instance unavailable, props-only update");
        }
    }
}

static int s_TargetCrash = -1; // [repack111] per-player skins removed (teleport kept)
// repack60: forward decls (definitions further below, after Photon Protect block)
static std::vector<std::string> _DumpPlayerProps(Il2CppObject* props);
static void _SendChatNoCD(const char* text);
static char g_chatBuf[256] = "";

// [repack64] Teleport local player onto another player (setup transforms)
static const MethodInfo* g_mRbSetVelocity = NULL; // [repack64] Rigidbody.set_velocity
static void TeleportLocalToPlayer(Il2CppObject* targetPlayer)
{
    if (!targetPlayer || !s_PlayerNetworkLocalPlayer) { LOGI("[Fix42] Teleport: no local/target"); return; }
    if (!Transform_get_position || !Transform_set_position || !Component_get_transform) return;
    if (!Transform_get_position->methodPointer || !Transform_set_position->methodPointer || !Component_get_transform->methodPointer) return;

    uintptr_t targetSetup = 0;
    for (auto& s : s_PlayersList)
    {
        uintptr_t pn = *(uintptr_t*)(s + OFF_BlPlayerSetup_PlayerNetwork);
        if (!pn) continue;
        uintptr_t pv = *(uintptr_t*)(pn + OFF_PlayerNetwork_PhotonView);
        if (!pv) continue;
        uintptr_t owner = *(uintptr_t*)(pv + OFF_PhotonView_Owner);
        if (owner == (uintptr_t)targetPlayer) { targetSetup = s; break; }
    }
    if (!targetSetup) { LOGI("[Fix42] Teleport: target setup not found (not spawned?)"); return; }

    uintptr_t lt = ((uintptr_t (*)(uintptr_t))(Component_get_transform->methodPointer))(s_PlayerNetworkLocalPlayer);
    uintptr_t tt = ((uintptr_t (*)(uintptr_t))(Component_get_transform->methodPointer))(targetSetup);
    if (!lt || !tt) { LOGI("[Fix42] Teleport: transform null lt=%p tt=%p", (void*)lt, (void*)tt); return; }

    Vector3 pos = ((Vector3 (*)(uintptr_t))(Transform_get_position->methodPointer))(tt);
    pos.Y += 1.5f; // hover a bit above the target to avoid ground clip

    // kill own velocity so physics doesn't drag us away from the spot
    if (g_mRbSetVelocity && g_mRbSetVelocity->methodPointer && Component_get_gameObject && Component_get_gameObject->methodPointer && GameObject_GetComponent && GameObject_GetComponent->methodPointer && Type_GetType && Type_GetType->methodPointer)
    {
        static Il2CppObject* s_rbType = NULL;
        if (!s_rbType) s_rbType = ((Il2CppObject* (*)(Il2CppObject*, void*))Type_GetType->methodPointer)((Il2CppObject*)API::il2cpp_string_new("UnityEngine.Rigidbody, UnityEngine"), NULL);
        Il2CppObject* go = ((Il2CppObject* (*)(uintptr_t, void*))Component_get_gameObject->methodPointer)(s_PlayerNetworkLocalPlayer, NULL);
        Il2CppObject* rb = (s_rbType && go) ? ((Il2CppObject* (*)(uintptr_t, Il2CppObject*, void*))GameObject_GetComponent->methodPointer)((uintptr_t)go, s_rbType, NULL) : NULL;
        if (!rb) // Rigidbody may live on the PlayerNetwork object instead of the setup
        {
            uintptr_t pn = *(uintptr_t*)(s_PlayerNetworkLocalPlayer + OFF_BlPlayerSetup_PlayerNetwork);
            if (pn)
            {
                Il2CppObject* go2 = ((Il2CppObject* (*)(uintptr_t, void*))Component_get_gameObject->methodPointer)(pn, NULL);
                if (go2) rb = ((Il2CppObject* (*)(uintptr_t, Il2CppObject*, void*))GameObject_GetComponent->methodPointer)((uintptr_t)go2, s_rbType, NULL);
            }
        }
        if (rb) ((void (*)(uintptr_t, Vector3, void*))g_mRbSetVelocity->methodPointer)((uintptr_t)rb, Vector3{0.0f, 0.0f, 0.0f}, NULL);
    }

    ((void (*)(uintptr_t, Vector3))(Transform_set_position->methodPointer))(lt, pos);
    LOGI("[Fix42] Teleport: actor=%d pos=%.2f %.2f %.2f", *(int*)((uintptr_t)targetPlayer + OFF_PhotonPlayer_ActorNumber), pos.X, pos.Y, pos.Z);
}

// [repack65] spinbot / sky resolves + custom sky color application
static const MethodInfo* g_mTpGetRot = NULL;          // Transform.get_rotation
static float g_spinAngle92 = 0.0f; // [repack92] SpinBot serialize-lie angle (deg)
static const MethodInfo* g_mRbGetVelocity = NULL;     // Rigidbody.get_velocity
static const MethodInfo* g_mRSGetSkybox = NULL;       // RenderSettings.get_skybox
static const MethodInfo* g_mRSSetFogColor = NULL;     // RenderSettings.set_fogColor
static const MethodInfo* g_mRSSetAmbientLight = NULL; // RenderSettings.set_ambientLight
static const MethodInfo* g_mMatSetColor = NULL;       // Material.SetColor(string, Color)
static const MethodInfo* g_mCreatePrimitive79 = NULL; // [repack79] GameObject.CreatePrimitive(PrimitiveType)
static const MethodInfo* g_mTpSetParent79 = NULL;     // [repack79] Transform.SetParent(Transform,bool)
static const MethodInfo* g_mTpSetLocalScale79 = NULL; // [repack79] Transform.set_localScale
static const MethodInfo* g_mTpSetLocalPos79 = NULL;   // [repack79] Transform.set_localPosition
static const MethodInfo* g_mRendGetMat79 = NULL;      // [repack79] Renderer.get_material
static const MethodInfo* g_mMatSetShader79 = NULL;    // [repack79] Material.set_shader
static const MethodInfo* g_mRSSetSkybox = NULL;       // [repack66] RenderSettings.set_skybox
static const MethodInfo* g_mShaderFind = NULL;        // [repack66] Shader.Find
static const MethodInfo* g_mMatCtor = NULL;           // [repack66] Material..ctor(Shader)
static const MethodInfo* g_mMatHasProperty = NULL;    // [repack66] Material.HasProperty
static Il2CppClass* g_MaterialKlass65 = NULL;         // [repack66] for il2cpp_object_new
// [cam164] tung tung sahur runtime objects
static const MethodInfo* g_mMeshCtor164 = NULL;       // Mesh..ctor()
static const MethodInfo* g_mMeshSetVerts164 = NULL;   // Mesh.set_vertices(Vector3[])
static const MethodInfo* g_mMeshSetUv164 = NULL;      // Mesh.set_uv(Vector2[])
static const MethodInfo* g_mMeshSetTris164 = NULL;    // Mesh.set_triangles(int[])
static const MethodInfo* g_mMeshRenorm164 = NULL;     // Mesh.RecalculateNormals()
static const MethodInfo* g_mMFSetShared164 = NULL;    // MeshFilter.set_sharedMesh(Mesh)
static const MethodInfo* g_mTexCtor164 = NULL;        // Texture2D..ctor(int,int)
static const MethodInfo* g_mTexSetPix164 = NULL;      // Texture2D.SetPixels32(Color32[])
static const MethodInfo* g_mTexApply164 = NULL;       // Texture2D.Apply()
static const MethodInfo* g_mRendSetEn164 = NULL;      // Renderer.set_enabled(bool)
static const MethodInfo* g_mRendSetMat164 = NULL;     // Renderer.set_material(Material)
static const MethodInfo* g_mTfSetParent164 = NULL;    // Transform.SetParent(Transform)
static const MethodInfo* g_mTfSetEuler164 = NULL;     // Transform.set_localEulerAngles(Vector3)
static const MethodInfo* g_mTfSetScale164 = NULL;     // Transform.set_localScale(Vector3)
static const MethodInfo* g_mGoGetCompStr164 = NULL;   // GameObject.GetComponent(string)
static const MethodInfo* g_mMatSetMainTex164 = NULL;  // Material.set_mainTexture(Texture)
static const MethodInfo* g_mGoGetCompsInCh164 = NULL; // GameObject.GetComponentsInChildren(Type)
static const MethodInfo* g_mMatCreate164 = NULL;       // Material.Create(string)
static const MethodInfo* g_mCompSetEn164 = NULL;      // Component.set_enabled(bool)
static Il2CppClass* g_MeshKlass164 = NULL;
static Il2CppClass* g_MeshFilterKlass164 = NULL;
static Il2CppClass* g_MeshRendererKlass164 = NULL;
static Il2CppClass* g_TexKlass164 = NULL;
static Il2CppClass* g_Color32Klass164 = NULL;
static Il2CppClass* g_Vector2Klass164 = NULL;
static Il2CppObject* s_tungGo164 = NULL;
static Il2CppObject* s_tungMesh164 = NULL;
static Il2CppObject* s_tungTex164 = NULL;
static Il2CppObject* s_tungMat164 = NULL;
static Il2CppObject* s_tungHide164[8] = {NULL};
static int s_tungHideN164 = 0;
static bool s_tungBuilt164 = false;
static float s_tungYaw164 = 0.0f;
static bool s_tungEnabled164 = true;
static Il2CppClass* g_Vector3Klass = NULL;
static Il2CppClass* g_Int32Klass = NULL;
static Il2CppClass* g_ComponentKlass164 = NULL;
static const MethodInfo* g_mGoAddComp79 = NULL;
static const MethodInfo* g_TexSetWrap164 = NULL;     // Texture.set_wrapMode(WrapMode)
static const MethodInfo* g_TexSetFilter164 = NULL;   // Texture.set_filterMode(FilterMode)
static Il2CppClass* g_TransformKlass164 = NULL;
struct ColorF65 { float r, g, b, a; };
static Il2CppObject* s_skyOrig66 = NULL;
static Il2CppObject* s_skyCustom66 = NULL;
static bool s_skyOn66 = false;
static bool s_skyFallbackLogged66 = false;
static void ApplySkyColor65()
{
    ColorF65 c{Menu.Game.skyColor[0], Menu.Game.skyColor[1], Menu.Game.skyColor[2], 1.0f};
    if (Menu.Game.bSkyColor)
    {
        if (!s_skyOn66)
        {
            s_skyOn66 = true;
            if (g_mRSGetSkybox && g_mRSGetSkybox->methodPointer)
                s_skyOrig66 = ((Il2CppObject* (*)(void*))g_mRSGetSkybox->methodPointer)(NULL);
            // [repack67] clone the original skybox material instead of
            // constructing one (Material..ctor(1) overload ambiguity between
            // Shader/string constructors was the repack66 crash source).
            if (!s_skyCustom66 && s_skyOrig66 && Object_Instantiate && Object_Instantiate->methodPointer)
                s_skyCustom66 = invoke<Il2CppObject*>(Object_Instantiate, NULL, s_skyOrig66);
            if (s_skyCustom66 && g_mRSSetSkybox && g_mRSSetSkybox->methodPointer)
                ((void (*)(Il2CppObject*, void*))g_mRSSetSkybox->methodPointer)(s_skyCustom66, NULL);
            LOGI("[Fix42] SkyCustom66: orig=%p custom=%p", (void*)s_skyOrig66, (void*)s_skyCustom66);
        }
        Il2CppObject* skyMat = s_skyCustom66 ? s_skyCustom66 : s_skyOrig66; // [repack67] clone preferred
        if (skyMat && g_mMatSetColor && g_mMatSetColor->methodPointer && g_mMatHasProperty && g_mMatHasProperty->methodPointer)
        {
            // fallback: tint whatever color props the original sky shader exposes
            const char* fullProps[] = {"_Tint", "_Color", "_SkyColor", "_TopColor", "_ZenithColor", "_FogColor"};
            const char* lowProps[] = {"_BottomColor", "_HorizonColor", "_GroundColor"};
            ColorF65 dark{c.r * 0.45f, c.g * 0.45f, c.b * 0.45f, 1.0f};
            for (auto p : fullProps)
            {
                Il2CppObject* pn = (Il2CppObject*)API::il2cpp_string_new(p);
                if (((bool (*)(uintptr_t, Il2CppObject*, void*))g_mMatHasProperty->methodPointer)((uintptr_t)skyMat, pn, NULL))
                    ((void (*)(uintptr_t, Il2CppObject*, ColorF65, void*))g_mMatSetColor->methodPointer)((uintptr_t)skyMat, pn, c, NULL);
            }
            for (auto p : lowProps)
            {
                Il2CppObject* pn = (Il2CppObject*)API::il2cpp_string_new(p);
                if (((bool (*)(uintptr_t, Il2CppObject*, void*))g_mMatHasProperty->methodPointer)((uintptr_t)skyMat, pn, NULL))
                    ((void (*)(uintptr_t, Il2CppObject*, ColorF65, void*))g_mMatSetColor->methodPointer)((uintptr_t)skyMat, pn, dark, NULL);
            }
            if (!s_skyFallbackLogged66) { s_skyFallbackLogged66 = true; LOGI("[Fix42] SkyCustom66: fallback tint on original skybox material"); }
        }
        if (g_mRSSetFogColor && g_mRSSetFogColor->methodPointer)
            ((void (*)(ColorF65, void*))g_mRSSetFogColor->methodPointer)(c, NULL);
        if (g_mRSSetAmbientLight && g_mRSSetAmbientLight->methodPointer)
        {
            ColorF65 amb{c.r * 0.6f, c.g * 0.6f, c.b * 0.6f, 1.0f};
            ((void (*)(ColorF65, void*))g_mRSSetAmbientLight->methodPointer)(amb, NULL);
        }
    }
    else if (s_skyOn66)
    {
        s_skyOn66 = false;
        if (s_skyOrig66 && g_mRSSetSkybox && g_mRSSetSkybox->methodPointer)
            ((void (*)(Il2CppObject*, void*))g_mRSSetSkybox->methodPointer)(s_skyOrig66, NULL);
        LOGI("[Fix42] SkyCustom66: original skybox restored");
    }
}

// [repack67] Delete ALL placed props + vehicles through Photon (networked
// destruction via PhotonNetwork.Destroy; server only accepts master/owner
// destroys, everything else is silently rejected there).
// [repack106] NETWORKED unfreeze: freeze bits (+0x58/+0x59) are serialized
// only by the PhotonView owner, so for other players' props we must first
// RequestOwnership and apply the unfreeze ONLY after IsMine flips true
// (applying earlier just gets overwritten by the real owner's stream).
// Pending items are retried from the bl_PlayerSetup LateUpdate tick.
struct UnfreezePending106 { uintptr_t item; int ageTicks; int ownTicks; int reqCooldown; };
static std::vector<UnfreezePending106> s_unfreezePending106;

static bool _OctoUnfreezeFrozen106(uintptr_t item)
{
    return *(bool *)(item + 0x58) || *(bool *)(item + 0x59);
}

static void _OctoApplyUnfreeze106(uintptr_t item)
{
    *(bool *)(item + 0x58) = false; // freeze/no-gravity flag (serialized bit0)
    *(bool *)(item + 0x94) = false;
    *(int *)(item + 0x90) = 0; // saved RigidbodyConstraints = None
    ((void (*)(uintptr_t, bool, void *))(libaddress + RVA_Class1846_SetKinematic))(item, false, NULL); // +0x59=false (serialized bit1) + rb.isKinematic=false
    uintptr_t rb106 = *(uintptr_t *)(item + 0x60);
    if (rb106 && ((bool (*)(uintptr_t, void *))(libaddress + RVA_Object_op_Implicit))(rb106, NULL))
    {
        ((void (*)(uintptr_t, bool, void *))(libaddress + RVA_Rigidbody_SetGravity))(rb106, true, NULL);
        ((void (*)(uintptr_t, int, void *))(libaddress + RVA_Rigidbody_SetConstraints))(rb106, 0, NULL);
    }
    ((void (*)(uintptr_t, void *))(libaddress + RVA_Class1846_ApplyFreezeState))(item, NULL);
    uintptr_t sc106 = *(uintptr_t *)(item + 0x68); // PhotonTransformView re-enable (apply disables it)
    if (sc106 && ((bool (*)(uintptr_t, void *))(libaddress + RVA_Object_op_Implicit))(sc106, NULL))
        ((void (*)(uintptr_t, bool, void *))(libaddress + RVA_Behaviour_SetEnabled))(sc106, true, NULL);
}

static void _OctoTickUnfreeze106()
{
    if (s_unfreezePending106.empty() || !libaddress) return;
    for (size_t i = 0; i < s_unfreezePending106.size();)
    {
        UnfreezePending106 &p106 = s_unfreezePending106[i];
        uintptr_t item106 = p106.item;
        if (!item106 || !((bool (*)(uintptr_t, void *))(libaddress + RVA_Object_op_Implicit))(item106, NULL))
        {
            s_unfreezePending106.erase(s_unfreezePending106.begin() + i);
            continue;
        }
        uintptr_t pv106 = ((uintptr_t (*)(uintptr_t, void *))(libaddress + RVA_MonoBehaviourPun_get_photonView))(item106, NULL);
        bool mine106 = pv106 && *(bool *)(pv106 + 0x68); // PhotonView.<IsMine> @0x68
        if (!mine106)
        {
            p106.ownTicks = 0;
            if (pv106 && ++p106.reqCooldown >= 3) // re-ask every ~3 ticks until granted
            {
                p106.reqCooldown = 0;
                ((void (*)(uintptr_t, void *))(libaddress + RVA_PhotonView_RequestOwnership))(pv106, NULL);
            }
            if (++p106.ageTicks > 40)
            {
                LOGI("[Fix42] UnfreezeAll106: ownership timeout item=%p (owner keeps it)", (void *)item106);
                s_unfreezePending106.erase(s_unfreezePending106.begin() + i);
                continue;
            }
            i++;
            continue;
        }
        // We own it now: clear freeze bits; the next Photon serialize sends
        // bit0=bit1=0 to everyone, receivers unfreeze too. Re-apply a few
        // ticks to beat any stale in-flight packet from the previous owner.
        _OctoApplyUnfreeze106(item106);
        p106.ageTicks = 0;
        if (++p106.ownTicks >= 3 && !_OctoUnfreezeFrozen106(item106))
        {
            s_unfreezePending106.erase(s_unfreezePending106.begin() + i);
            continue;
        }
        i++;
    }
}

static void UnfreezeAllProps106()
{
    if (!libaddress || !Type_GetType || !Type_GetType->methodPointer || !Resources_FindObjectsOfTypeAll || !Resources_FindObjectsOfTypeAll->methodPointer) { LOGI("[Fix42] UnfreezeAll106: unresolved helpers"); return; }
    Il2CppObject *t106 = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)((Il2CppObject *)API::il2cpp_string_new("Class1846, Assembly-CSharp"), NULL);
    if (!t106) { LOGI("[Fix42] UnfreezeAll106: Class1846 type failed"); return; }
    Il2CppObject *arrObj = ((Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer)(t106, NULL);
    Il2CppArraySize *arr = (Il2CppArraySize *)arrObj;
    if (!arr || arr->max_length > 2048) { LOGI("[Fix42] UnfreezeAll106: bad arr len=%llu", arr ? (unsigned long long)arr->max_length : 0ULL); return; }
    Il2CppObject **vec = (Il2CppObject **)arr->vector;
    int unf106 = 0, queued106 = 0;
    for (size_t i = 0; i < arr->max_length; i++)
    {
        uintptr_t item = (uintptr_t)vec[i];
        if (!item) continue;
        if (!((bool (*)(uintptr_t, void *))(libaddress + RVA_Object_op_Implicit))(item, NULL)) continue;
        if (!_OctoUnfreezeFrozen106(item)) continue;
        uintptr_t pv106 = ((uintptr_t (*)(uintptr_t, void *))(libaddress + RVA_MonoBehaviourPun_get_photonView))(item, NULL);
        if (pv106 && *(bool *)(pv106 + 0x68)) // already mine -> unfreeze now, serialize will broadcast it
        {
            _OctoApplyUnfreeze106(item);
            unf106++;
        }
        else // someone else's -> take ownership first, tick applies after transfer
        {
            bool seen106 = false;
            for (auto &q106 : s_unfreezePending106) if (q106.item == item) { seen106 = true; break; }
            if (!seen106) s_unfreezePending106.push_back({item, 0, 0, 0});
            if (pv106) ((void (*)(uintptr_t, void *))(libaddress + RVA_PhotonView_RequestOwnership))(pv106, NULL);
            queued106++;
        }
    }
    LOGI("[Fix42] UnfreezeAll106: immediate=%d queuedOwnership=%d pendingNow=%zu", unf106, queued106, s_unfreezePending106.size());
}

static void DeleteAllPropsVehicles67()
{
    int tried = 0;
    if (!g_mPhDestroy || !g_mPhDestroy->methodPointer) { LOGI("[Fix42] DeleteAll: PhotonNetwork.Destroy unresolved"); return; }
    auto phDestroy = (void (*)(Il2CppObject*, void*))g_mPhDestroy->methodPointer; // static (GameObject, MethodInfo*)

    // --- props: bl_BuildManager.buildSpawnObjects (List<GameObject> @0x70)
    if (Type_GetType && Type_GetType->methodPointer && Resources_FindObjectsOfTypeAll && Resources_FindObjectsOfTypeAll->methodPointer)
    {
        Il2CppObject* bmType = ((Il2CppObject* (*)(Il2CppObject*, void*))Type_GetType->methodPointer)((Il2CppObject*)API::il2cpp_string_new("bl_BuildManager, Assembly-CSharp"), NULL);
        if (bmType)
        {
            Il2CppObject* arrObj = ((Il2CppObject* (*)(Il2CppObject*, void*))Resources_FindObjectsOfTypeAll->methodPointer)(bmType, NULL);
            Il2CppArraySize* arr = (Il2CppArraySize*)arrObj;
            if (arr && arr->max_length > 0 && arr->max_length <= 64)
            {
                Il2CppObject** vec = (Il2CppObject**)arr->vector;
                for (size_t i = 0; i < arr->max_length; i++)
                {
                    Il2CppObject* bm = vec[i];
                    if (!bm) continue;
                    Il2CppObject* list = *(Il2CppObject**)((uintptr_t)bm + 0x70);
                    if (!list) continue;
                    Il2CppObject* itemsArr = *(Il2CppObject**)((uintptr_t)list + 0x10); // List<GameObject>._items (array obj)
                    int sz = *(int*)((uintptr_t)list + 0x18);                            // List._size
                    if (!itemsArr || sz < 0 || sz > 4096) { LOGI("[Fix42] DeleteAll: bad prop list sz=%d items=%p", sz, (void*)itemsArr); continue; }
                    Il2CppObject** items = (Il2CppObject**)((uintptr_t)itemsArr + 0x20); // array elements
                    for (int k = 0; k < sz; k++)
                    {
                        Il2CppObject* go = items[k];
                        if (go) { tried++; phDestroy(go, NULL); }
                    }
                    // clear our local registry copy so game code won't touch dead refs
                    Il2CppClass* lc = *(Il2CppClass**)list;
                    if (lc)
                    {
                        const MethodInfo* clearM = lib::il2cpp_find_method(lc, "Clear", 0);
                        if (clearM && clearM->methodPointer)
                            ((void (*)(Il2CppObject*, void*))clearM->methodPointer)(list, NULL);
                    }
                    LOGI("[Fix42] DeleteAll: props attempted=%d", sz);
                }
            }
            else LOGI("[Fix42] DeleteAll: BuildManager not found (arr=%p len=%llu)", (void*)arr, arr ? (unsigned long long)arr->max_length : 0ULL);
        }
        else LOGI("[Fix42] DeleteAll: bl_BuildManager type resolve failed");
    }

    // --- vehicles: every Transport instance in the scene
    if (Type_GetType && Type_GetType->methodPointer && Resources_FindObjectsOfTypeAll && Resources_FindObjectsOfTypeAll->methodPointer && Component_get_gameObject && Component_get_gameObject->methodPointer)
    {
        Il2CppObject* trType = ((Il2CppObject* (*)(Il2CppObject*, void*))Type_GetType->methodPointer)((Il2CppObject*)API::il2cpp_string_new((std::string(CLS_TRANSPORT_CANDIDATE) + ", Assembly-CSharp").c_str()), NULL);
        if (trType)
        {
            Il2CppObject* arrObj = ((Il2CppObject* (*)(Il2CppObject*, void*))Resources_FindObjectsOfTypeAll->methodPointer)(trType, NULL);
            Il2CppArraySize* arr = (Il2CppArraySize*)arrObj;
            if (arr && arr->max_length <= 512)
            {
                Il2CppObject** vec = (Il2CppObject**)arr->vector;
                int vc = 0;
                for (size_t i = 0; i < arr->max_length; i++)
                {
                    Il2CppObject* inst = vec[i];
                    if (!inst) continue;
                    Il2CppObject* go = ((Il2CppObject* (*)(uintptr_t, void*))Component_get_gameObject->methodPointer)((uintptr_t)inst, NULL);
                    if (!go) continue;
                    tried++; phDestroy(go, NULL); vc++;
                }
                LOGI("[Fix42] DeleteAll: vehicles attempted=%d", vc);
            }
        }
        else LOGI("[Fix42] DeleteAll: transport type resolve failed");
    }
    LOGI("[Fix42] DeleteAll: total destroy calls=%d (server rejects non-master/non-owner)", tried);
}

static float TickPerFrame = 1.0f;
static int FrameRate = 120;
static bool s_unlockAllArmed91 = false; // [repack91] set by Unlock ALL button; re-applied on shop Start/AcceptPlayer
static bool _OctoUnlockArmed113() { return s_unlockAllArmed91 || Menu.Game.bInAppSpoof; } // [repack113] InApp Spoof toggle arms unlock too


// [repack107] Pets: unlimited spawn of any pet, previous pets stay alive.
// Game path: PlayerNetwork.SetPet(prefabName) destroys the old pet via
// PhotonNetwork.Destroy(oldGO) and spawns the new one with
// PhotonNetwork.Instantiate(name,pos,rot,group=1,null) + Pet.SetupPlayer.
// We swallow Destroy() for every pet we spawned/kept (network-wide: the
// destroy event is simply never sent), and spawn additional pets directly
// through PhotonNetwork.Instantiate (no shop/mode/single-pet limits).
static std::vector<uintptr_t> s_keptPets107;      // GameObjects to protect from Destroy
static std::vector<std::string> s_petNames107;    // enumerated pet prefab names
static int s_petSpawnSeq107 = 0;

static std::string _PetReadStr107(Il2CppString *s)
{
    if (!s) return "";
    int32_t len = *(int32_t *)((uintptr_t)s + 0x10);
    if (len < 0 || len > 512) return "";
    const uint16_t *ch = (const uint16_t *)((uintptr_t)s + 0x14);
    std::string out;
    for (int32_t i = 0; i < len; i++)
    {
        uint32_t c = ch[i];
        if (c >= 0xD800 && c <= 0xDBFF && i + 1 < len && ch[i + 1] >= 0xDC00 && ch[i + 1] <= 0xDFFF)
            c = 0x10000 + ((c - 0x800) << 10) + (ch[++i] - 0xDC00);
        if (c < 0x80) out += (char)c;
        else if (c < 0x800) { out += (char)(0xC0 | (c >> 6)); out += (char)(0x80 | (c & 0x3F)); }
        else if (c < 0x10000) { out += (char)(0xE0 | (c >> 12)); out += (char)(0x80 | ((c >> 6) & 0x3F)); out += (char)(0x80 | (c & 0x3F)); }
        else { out += (char)(0xF0 | (c >> 18)); out += (char)(0x80 | ((c >> 12) & 0x3F)); out += (char)(0x80 | ((c >> 6) & 0x3F)); out += (char)(0x80 | (c & 0x3F)); }
    }
    return out;
}

static uintptr_t _PetLocalPN107()
{
    if (!s_PlayerNetworkLocalPlayer) return 0;
    uintptr_t pn = *(uintptr_t *)(s_PlayerNetworkLocalPlayer + OFF_BlPlayerSetup_PlayerNetwork); // BPS+0x28 (PlayerNetwork)
    return pn ? pn : s_PlayerNetworkLocalPlayer;
}

static void _PetKeepGO107(uintptr_t go)
{
    if (!go) return;
    if (std::find(s_keptPets107.begin(), s_keptPets107.end(), go) == s_keptPets107.end())
        s_keptPets107.push_back(go);
}

// --- PhotonNetwork.Destroy(GameObject) hook: swallow destroys of kept pets
void (*PhotonDestroyGO107Orig)(uintptr_t, void *);
static void _PhotonDestroyGO107(uintptr_t go, void *mi)
{
    if (Menu.Game.bPetKeepAll && go && std::find(s_keptPets107.begin(), s_keptPets107.end(), go) != s_keptPets107.end())
    {
        LOGI("[Pet107] swallowed PhotonNetwork.Destroy of kept pet GO=%p", (void *)go);
        return;
    }
    if (PhotonDestroyGO107Orig) PhotonDestroyGO107Orig(go, mi);
}

// --- PlayerNetwork.SetPet(string) hook: register pets so they join the kept set
void (*PNSetPet107Orig)(uintptr_t, uintptr_t, void *);
static void _PNSetPet107(uintptr_t inst, uintptr_t nameStr, void *mi)
{
    bool local107 = (inst == _PetLocalPN107());
    uintptr_t oldGo107 = 0;
    if (local107 && Menu.Game.bPetKeepAll && Component_get_gameObject && Component_get_gameObject->methodPointer)
    {
        uintptr_t oldPet = *(uintptr_t *)(inst + 0x100); // PlayerNetwork.field_0x100 (Pet)
        if (oldPet) oldGo107 = ((uintptr_t (*)(uintptr_t, void *))(Component_get_gameObject->methodPointer))(oldPet, NULL);
    }
    if (PNSetPet107Orig) PNSetPet107Orig(inst, nameStr, mi);
    if (local107 && Menu.Game.bPetKeepAll && Component_get_gameObject && Component_get_gameObject->methodPointer)
    {
        _PetKeepGO107(oldGo107);
        uintptr_t newPet = *(uintptr_t *)(inst + 0x100);
        if (newPet) _PetKeepGO107(((uintptr_t (*)(uintptr_t, void *))(Component_get_gameObject->methodPointer))(newPet, NULL));
    }
}

static bool _PetList107(uintptr_t list, Il2CppObject ***itemsOut, int *countOut)
{
    if (!list) return false;
    Il2CppObject *itemsArr = *(Il2CppObject **)(list + 0x10); // List<T>._items
    int sz = *(int *)(list + 0x18);                            // List<T>._size
    if (!itemsArr || sz < 0 || sz > 4096) return false;
    *itemsOut = (Il2CppObject **)((uintptr_t)itemsArr + 0x20);
    *countOut = sz;
    return true;
}

static void _PetAddName107(const std::string &nm)
{
    if (nm.empty()) return;
    if (std::find(s_petNames107.begin(), s_petNames107.end(), nm) == s_petNames107.end())
        s_petNames107.push_back(nm);
}

static void _PetRefreshList107()
{
    s_petNames107.clear();
    if (!libaddress || !Type_GetType || !Type_GetType->methodPointer || !Resources_FindObjectsOfTypeAll || !Resources_FindObjectsOfTypeAll->methodPointer)
    {
        LOGI("[Pet107] refresh: unresolved helpers"); return;
    }
    // --- source 1: new shop (Class1647 -> bl_AllCatalogData catalogs -> Class908 items)
    {
        Il2CppObject *t1647 = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)((Il2CppObject *)API::il2cpp_string_new("Class1647, Assembly-CSharp"), NULL);
        Il2CppObject *arrObj = t1647 ? ((Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer)(t1647, NULL) : NULL;
        Il2CppArraySize *arr = (Il2CppArraySize *)arrObj;
        if (arr && arr->max_length <= 64)
        {
            Il2CppObject **vec = (Il2CppObject **)arr->vector;
            for (size_t i = 0; i < arr->max_length; i++)
            {
                uintptr_t inst1647 = (uintptr_t)vec[i];
                if (!inst1647) continue;
                uintptr_t allCat = *(uintptr_t *)(inst1647 + 0xB8); // bl_AllCatalogData
                if (!allCat) continue;
                const int listOffs[4] = {0x20, 0x28, 0x30, 0x38}; // Props/Vehicles/Player/Others catalog lists
                for (int li = 0; li < 4; li++)
                {
                    Il2CppObject **cats = NULL; int catCount = 0;
                    if (!_PetList107(*(uintptr_t *)(allCat + listOffs[li]), &cats, &catCount)) continue;
                    for (int ci = 0; ci < catCount; ci++)
                    {
                        uintptr_t cat = (uintptr_t)cats[ci];
                        if (!cat) continue;
                        std::string catName = _PetReadStr107(*(Il2CppString **)(cat + 0x18)); // nameCatalog
                        int catType = *(int *)(cat + 0x60);                                    // catalogType (Pets==8)
                        std::string lowName;
                        for (char c : catName) lowName += (char)tolower((unsigned char)c);
                        bool isPetCat = (catType == 8) || (lowName.find("pet") != std::string::npos);
                        Il2CppObject **items = NULL; int itemCount = 0;
                        if (!_PetList107(*(uintptr_t *)(cat + 0x38), &items, &itemCount)) continue; // m_ItemData
                        LOGI("[Pet107] catalog '%s' type=%d items=%d pet=%d", catName.c_str(), catType, itemCount, isPetCat ? 1 : 0);
                        if (!isPetCat) continue;
                        for (int ii = 0; ii < itemCount; ii++)
                        {
                            uintptr_t item = (uintptr_t)items[ii];
                            if (!item) continue;
                            std::string s40 = _PetReadStr107(*(Il2CppString **)(item + 0x40));
                            std::string s10 = _PetReadStr107(*(Il2CppString **)(item + 0x10));
                            _PetAddName107(!s40.empty() ? s40 : s10);
                        }
                    }
                }
            }
        }
        else LOGI("[Pet107] Class1647 not found (arr=%p)", (void *)arr);
    }
    // --- source 2 (fallback): legacy bl_Shop.m_PetItems (ShopItemBase name @0x20, ObscuredString)
    if (s_petNames107.empty())
    {
        uintptr_t shop107 = ((uintptr_t (*)(void))(libaddress + RVA_BlShop_GetInstance))();
        Il2CppObject **petItems = NULL; int petCount = 0;
        if (shop107 && _PetList107(*(uintptr_t *)(shop107 + 0xC8), &petItems, &petCount))
        {
            for (int i = 0; i < petCount; i++)
            {
                uintptr_t item = (uintptr_t)petItems[i];
                if (!item) continue;
                uintptr_t osPtr = *(uintptr_t *)(item + 0x20); // ObscuredString field_0x20
                if (!osPtr) continue;
                Il2CppString *dec = ((Il2CppString *(*)(uintptr_t, void *))(libaddress + RVA_ObscuredString_GetDecrypted))(osPtr, NULL);
                _PetAddName107(_PetReadStr107(dec));
            }
            LOGI("[Pet107] legacy m_PetItems fallback count=%d", petCount);
        }
    }
    LOGI("[Pet107] refresh done: %zu pet prefab names", s_petNames107.size());
    for (auto &nm107 : s_petNames107) LOGI("[Pet107]  pet: %s", nm107.c_str());
}


// [repack109] Native pet spawn (PlayerNetwork.SetPet) also binds the AI target holder:
//   ai = [pet+0x40] (_AI); tgt = [ai+0x28]; *(tgt+0x88) = get_transform([PN+0x50]=PlayerSetup)
// r107 skipped this, so PetTargetChoiser had no target and pets just stood still.
static std::vector<std::pair<uintptr_t, int>> s_petBindPending109;
static bool _PetBindAITarget109(uintptr_t pet109, uintptr_t pn109)
{
    if (!pet109 || !pn109 || !Component_get_transform || !Component_get_transform->methodPointer) return false;
    uintptr_t ai109 = *(uintptr_t *)(pet109 + 0x40); // Pet._AI
    if (!ai109) return false;
    uintptr_t tgt109 = *(uintptr_t *)(ai109 + 0x28);
    if (!tgt109) return false;
    uintptr_t src109 = *(uintptr_t *)(pn109 + 0x50); // PlayerSetup component on PlayerNetwork
    if (!src109) src109 = pn109;
    uintptr_t tr109 = ((uintptr_t (*)(uintptr_t, void *))(Component_get_transform->methodPointer))(src109, NULL);
    if (!tr109) return false;
    *(uintptr_t *)(tgt109 + 0x88) = tr109;
    LOGI("[Pet109] AI target bound pet=%p ai=%p tgt=%p tr=%p", (void *)pet109, (void *)ai109, (void *)tgt109, (void *)tr109);
    return true;
}
static void _PetTryBindPending109()
{
    if (s_petBindPending109.empty()) return;
    uintptr_t pn109 = _PetLocalPN107();
    if (!pn109) return;
    for (size_t i = s_petBindPending109.size(); i-- > 0;)
    {
        if (_PetBindAITarget109(s_petBindPending109[i].first, pn109) || ++s_petBindPending109[i].second > 600)
            s_petBindPending109.erase(s_petBindPending109.begin() + (long)i);
    }
}

static bool _PetSpawn107(const std::string &prefabName)
{
    if (!libaddress || !PhotonNetwork_Instantiate || !PhotonNetwork_Instantiate->methodPointer)
    {
        LOGI("[Pet107] spawn '%s': Instantiate unresolved", prefabName.c_str()); return false;
    }
    uintptr_t pn107 = _PetLocalPN107();
    if (!pn107 || !Component_get_transform || !Component_get_transform->methodPointer || !Transform_get_position || !Transform_get_position->methodPointer)
    {
        LOGI("[Pet107] spawn '%s': no local player yet", prefabName.c_str()); return false;
    }
    uintptr_t tr107 = ((uintptr_t (*)(uintptr_t, void *))(Component_get_transform->methodPointer))(pn107, NULL);
    Vector3 pos107 = ((Vector3 (*)(uintptr_t, void *))(Transform_get_position->methodPointer))(tr107, NULL);
    Quaternion rot107 = {0.0f, 0.0f, 0.0f, 1.0f};
    if (g_mTpGetRot && g_mTpGetRot->methodPointer)
        rot107 = ((Quaternion (*)(uintptr_t, void *))(g_mTpGetRot->methodPointer))(tr107, NULL);
    // fan out around the player so multiple pets do not stack in one spot
    float ang107 = (float)(++s_petSpawnSeq107) * 0.7f;
    pos107.X += cosf(ang107) * 1.5f;
    pos107.Z += sinf(ang107) * 1.5f;
    pos107.Y += 0.5f;
    Il2CppObject *go107 = ((Il2CppObject *(*)(Il2CppString *, Vector3, Quaternion, uint8_t, Il2CppObject *, void *))(PhotonNetwork_Instantiate->methodPointer))(
        API::il2cpp_string_new(prefabName.c_str()), pos107, rot107, (uint8_t)1, NULL, NULL);
    if (!go107) { LOGI("[Pet107] spawn '%s': PhotonNetwork.Instantiate returned null", prefabName.c_str()); return false; }
    ((void (*)(uintptr_t, Il2CppString *, void *))(libaddress + RVA_Object_SetName))((uintptr_t)go107, API::il2cpp_string_new(prefabName.c_str()), NULL);
    uintptr_t pet107 = 0;
    if (Type_GetType && Type_GetType->methodPointer && GameObject_GetComponent && GameObject_GetComponent->methodPointer)
    {
        Il2CppObject *petType = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)((Il2CppObject *)API::il2cpp_string_new("Pet, Assembly-CSharp"), NULL);
        if (petType) pet107 = ((uintptr_t (*)(uintptr_t, Il2CppObject *, void *))(GameObject_GetComponent->methodPointer))((uintptr_t)go107, petType, NULL);
    }
    if (!pet107) { LOGI("[Pet107] spawn '%s': Pet component not found on GO (kept anyway)", prefabName.c_str()); }
    else
    {
        ((void (*)(uintptr_t, uintptr_t, void *))(libaddress + RVA_Pet_SetupPlayer))(pet107, pn107, NULL); // Pet.SetupPlayer(localPN)
        *(uintptr_t *)(pn107 + 0x100) = pet107; // PlayerNetwork current-pet slot (previous pets stay alive regardless)
        if (!_PetBindAITarget109(pet107, pn107)) s_petBindPending109.push_back({pet107, 0}); // [repack109] Pet.Start may lag; tick binds later
    }
    _PetKeepGO107((uintptr_t)go107);
    LOGI("[Pet107] spawned '%s' GO=%p keptTotal=%zu", prefabName.c_str(), (void *)go107, s_keptPets107.size());
    return true;
}

static void _PetSpawnMany107(const std::string &prefabName, int repeats)
{
    for (int i = 0; i < repeats; i++) _PetSpawn107(prefabName);
}

// [repack109] Room spawn-menu unlock (spawn menu -> Player tab -> Hats; Weapons tab).
// Weapons (BaseData in catalog m_WeaponDatas): isCheckOnBuy CryptoBool @0x70 = false
//   (card builder 0x24BF950: decrypt==false -> card shown/available).
// Hats/accessories (Class908 in m_ItemData): CryptoBool @0x34 = false
//   (card builders 0x24BAA1C/0x24BE274 gate on it), ObscuredBool @0x28 = true (owned).
// DELIBERATELY no writes to @0x54/@0x22/@0x23 and no writes to Props/Vehicles item data:
// r108 zeroed @0x54 on vehicle items and cars stopped spawning. CryptoBool ctor is resolved
// by a garbage metadata class name (always NULL) -> direct RVA fallback 0x24F932C.
static void _OctoCryptoBoolSet109(uintptr_t addr109, bool val109)
{
    void (*fn109)(uintptr_t, bool) = CryptoBool_CryptoBool;
    if (!fn109 && libaddress) fn109 = (void (*)(uintptr_t, bool))(libaddress + RVA_CryptoBool_Ctor);
    if (fn109) fn109(addr109, val109);
}
static int _OctoUnlockRoomMenu109()
{
    if (!libaddress || !Type_GetType || !Type_GetType->methodPointer || !Resources_FindObjectsOfTypeAll || !Resources_FindObjectsOfTypeAll->methodPointer) return 0;
    Il2CppObject *t1647 = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)((Il2CppObject *)API::il2cpp_string_new("Class1647, Assembly-CSharp"), NULL);
    Il2CppObject *arrObj = t1647 ? ((Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer)(t1647, NULL) : NULL;
    Il2CppArraySize *arr = (Il2CppArraySize *)arrObj;
    if (!arr || arr->max_length > 64) return 0;
    Il2CppObject **vec = (Il2CppObject **)arr->vector;
    static int s_log109 = 0;
    int cats109 = 0, wpn109 = 0, hat109 = 0;
    const int listOffs109[4] = {0x20, 0x28, 0x30, 0x38}; // Props/Vehicles/Player/Others
    for (size_t i = 0; i < arr->max_length; i++)
    {
        uintptr_t inst1647 = (uintptr_t)vec[i];
        if (!inst1647) continue;
        uintptr_t allCat = *(uintptr_t *)(inst1647 + 0xB8);
        if (!allCat) continue;
        for (int li = 0; li < 4; li++)
        {
            Il2CppObject **cats = NULL; int catCount = 0;
            if (!_PetList107(*(uintptr_t *)(allCat + listOffs109[li]), &cats, &catCount)) continue;
            for (int ci = 0; ci < catCount; ci++)
            {
                uintptr_t cat = (uintptr_t)cats[ci];
                if (!cat) continue;
                cats109++;
                // weapons: m_WeaponDatas (BaseData) -> isCheckOnBuy @0x70 = false
                Il2CppObject **witems = NULL; int wCount = 0;
                if (_PetList107(*(uintptr_t *)(cat + 0x40), &witems, &wCount))
                {
                    for (int wi = 0; wi < wCount; wi++)
                    {
                        uintptr_t w109 = (uintptr_t)witems[wi];
                        if (!w109) continue;
                        _OctoCryptoBoolSet109(w109 + 0x70, false);
                        wpn109++;
                    }
                }
                // hats/accessories: only Player(2)/Others(3) catalogs -> Class908 @0x34=false, @0x28=true
                if (li >= 2)
                {
                    Il2CppObject **items = NULL; int itemCount = 0;
                    if (!_PetList107(*(uintptr_t *)(cat + 0x38), &items, &itemCount)) continue;
                    for (int ii = 0; ii < itemCount; ii++)
                    {
                        uintptr_t item = (uintptr_t)items[ii];
                        if (!item) continue;
                        _OctoCryptoBoolSet109(item + 0x34, false);
                        if (ObscuredBool_ObscuredBool) ObscuredBool_ObscuredBool(item + 0x28, true);
                        hat109++;
                    }
                }
            }
        }
    }
    if ((wpn109 || hat109) && (++s_log109 % 20 == 1)) LOGI("[Unlock109] catalogs=%d weapons=%d hats=%d cryptoCtorResolved=%p", cats109, wpn109, hat109, (void *)CryptoBool_CryptoBool);
    return cats109;
}

// [repack114] r88-era PlayerCanvas catalog path, run continuously while armed.
// In local/offline rooms the Class1647 enumeration finds no (server) catalogs,
// so walk PlayerCanvas->PropsUI->bl_AllCatalogData like repack88 did.
// localOnly114 (Class1647 found nothing): also apply r88 semantics
// CryptoBool@0x23=false + ObscuredBool@0x28=false. In MP the r109 path
// already handled these objects (@0x28=true) and stays untouched.
static void _OctoUnlockPlayerCanvas114(bool localOnly114)
{
    if (!libaddress) return;
    uintptr_t canvas114 = ((uintptr_t(*)(void))(libaddress + RVA_PlayerCanvas_GetInstance))();
    if (!canvas114) return;
    uintptr_t propsUI114 = *(uintptr_t *)(canvas114 + OFF_PlayerCanvas_PropsUI);
    if (!propsUI114) return;
    uintptr_t allCat114 = *(uintptr_t *)(propsUI114 + OFF_PropsUI_AllCatalogData);
    if (!allCat114) return;
    static int s_log114 = 0;
    int cats114 = 0, wpn114 = 0, hat114 = 0;
    const uintptr_t wOffs114[4] = {(uintptr_t)OFF_AllCatalog_W1, (uintptr_t)OFF_AllCatalog_W2, (uintptr_t)OFF_AllCatalog_W3, (uintptr_t)OFF_AllCatalog_W4};
    for (int wi2 = 0; wi2 < 4; wi2++)
    {
        uintptr_t wrap114 = *(uintptr_t *)(allCat114 + wOffs114[wi2]);
        if (!wrap114) continue;
        Il2CppObject **catsL114 = NULL; int catCount114 = 0;
        if (!_PetList107(*(uintptr_t *)(wrap114 + (uintptr_t)OFF_Wrapper_CatalogList), &catsL114, &catCount114)) continue;
        for (int ci = 0; ci < catCount114; ci++)
        {
            uintptr_t cat114 = (uintptr_t)catsL114[ci];
            if (!cat114) continue;
            cats114++;
            _OctoCryptoBoolSet109(cat114 + (uintptr_t)OFF_CatalogData_CheckOnBuy, false);
            Il2CppObject **witems114 = NULL; int wCount114 = 0;
            if (_PetList107(*(uintptr_t *)(cat114 + 0x40), &witems114, &wCount114))
            {
                for (int j = 0; j < wCount114; j++)
                {
                    uintptr_t w114 = (uintptr_t)witems114[j];
                    if (!w114) continue;
                    _OctoCryptoBoolSet109(w114 + 0x70, false); // weapon isCheckOnBuy = false
                    wpn114++;
                }
            }
            Il2CppObject **items114 = NULL; int itemCount114 = 0;
            if (_PetList107(*(uintptr_t *)(cat114 + (uintptr_t)OFF_CatalogData_ItemData), &items114, &itemCount114))
            {
                for (int j = 0; j < itemCount114; j++)
                {
                    uintptr_t it114 = (uintptr_t)items114[j];
                    if (!it114) continue;
                    _OctoCryptoBoolSet109(it114 + 0x34, false);
                    if (localOnly114)
                    {
                        _OctoCryptoBoolSet109(it114 + 0x23, false);
                        if (ObscuredBool_ObscuredBool) ObscuredBool_ObscuredBool(it114 + 0x28, false);
                    }
                    hat114++;
                }
            }
        }
    }
    if ((wpn114 || hat114) && (++s_log114 % 20 == 1)) LOGI("[Unlock114] canvasPath localOnly=%d catalogs=%d weapons=%d hats=%d", (int)localOnly114, cats114, wpn114, hat114);
}

// [repack110] hat/backpack Photon props (keys from the older external source: "pHs"/"pBs", Byte)
static void _OctoSetPlayerByteProp110(const char *key110, uint8_t v110)
{
    Il2CppObject *localPlayer = invoke<Il2CppObject *>(PhotonNetwork_get_LocalPlayer, NULL);
    if (!localPlayer) { LOGI("[Id110] set %s: no local player", key110); return; }
    Il2CppObject *hashtable = *(Il2CppObject **)((uintptr_t)localPlayer + OFF_PhotonPlayer_CustomProperties);
    if (!hashtable || !Byte110) { LOGI("[Id110] set %s: no hashtable/byteclass ht=%p byte=%p", key110, (void *)hashtable, (void *)Byte110); return; }
    invoke<Il2CppObject *>(Hashtable_set_Item, hashtable, API::il2cpp_string_new(key110), API::il2cpp_value_box(Byte110, &v110));
    SetPlayerHashtable(localPlayer, hashtable);
    LOGI("[Id110] set %s=%d", key110, (int)v110);
}

// [repack110] find BaseData weapon by itemID (@0x20) across all catalog m_WeaponDatas (@0x40)
static uintptr_t _OctoFindBaseDataByItemID110(int id110)
{
    if (!libaddress || !Type_GetType || !Type_GetType->methodPointer || !Resources_FindObjectsOfTypeAll || !Resources_FindObjectsOfTypeAll->methodPointer) return 0;
    Il2CppObject *t1647 = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)((Il2CppObject *)API::il2cpp_string_new("Class1647, Assembly-CSharp"), NULL);
    Il2CppObject *arrObj = t1647 ? ((Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer)(t1647, NULL) : NULL;
    Il2CppArraySize *arr = (Il2CppArraySize *)arrObj;
    if (!arr || arr->max_length > 64) return 0;
    Il2CppObject **vec = (Il2CppObject **)arr->vector;
    const int listOffs110[4] = {0x20, 0x28, 0x30, 0x38};
    for (size_t i = 0; i < arr->max_length; i++)
    {
        uintptr_t inst1647 = (uintptr_t)vec[i];
        if (!inst1647) continue;
        uintptr_t allCat = *(uintptr_t *)(inst1647 + 0xB8);
        if (!allCat) continue;
        for (int li = 0; li < 4; li++)
        {
            Il2CppObject **cats = NULL; int catCount = 0;
            if (!_PetList107(*(uintptr_t *)(allCat + listOffs110[li]), &cats, &catCount)) continue;
            for (int ci = 0; ci < catCount; ci++)
            {
                uintptr_t cat = (uintptr_t)cats[ci];
                if (!cat) continue;
                Il2CppObject **witems = NULL; int wCount = 0;
                if (!_PetList107(*(uintptr_t *)(cat + 0x40), &witems, &wCount)) continue;
                for (int wi = 0; wi < wCount; wi++)
                {
                    uintptr_t w110 = (uintptr_t)witems[wi];
                    if (w110 && *(int *)(w110 + 0x20) == id110) return w110; // BaseData.itemID
                }
            }
        }
    }
    return 0;
}

// [repack110] weapon-in-hand swap by ID: PlayerShooter.WeaponData (+0x38) <- BaseData.m_WeaponData (+0x68)
static void _OctoApplyWeaponID110(int id110)
{
    uintptr_t pn110 = _PetLocalPN107();
    if (!pn110) { LOGI("[Weapon110] id=%d: no local player yet", id110); return; }
    uintptr_t shooter110 = *(uintptr_t *)(pn110 + 0x48); // PlayerNetwork.PlayerShooter
    if (!shooter110) { LOGI("[Weapon110] id=%d: no shooter on PN", id110); return; }
    uintptr_t bd110 = _OctoFindBaseDataByItemID110(id110);
    if (!bd110) { LOGI("[Weapon110] id=%d: BaseData not found in catalogs", id110); return; }
    uintptr_t wd110 = *(uintptr_t *)(bd110 + 0x68);
    LOGI("[Weapon110] id=%d bd=%p wd=%p shooter=%p oldWd=%p", id110, (void *)bd110, (void *)wd110, (void *)shooter110, (void *)*(uintptr_t *)(shooter110 + 0x38));
    if (wd110) *(uintptr_t *)(shooter110 + 0x38) = wd110;
}

static void _PetClearKept107()
{
    int destroyed107 = 0;
    for (uintptr_t go107 : s_keptPets107)
    {
        if (!go107) continue;
        if (PhotonDestroyGO107Orig) PhotonDestroyGO107Orig(go107, NULL); // bypass our own swallow-hook
        else if (g_mPhDestroy && g_mPhDestroy->methodPointer) ((void (*)(Il2CppObject *, void *))(g_mPhDestroy->methodPointer))((Il2CppObject *)go107, NULL);
        destroyed107++;
    }
    s_keptPets107.clear();
    uintptr_t pn107 = _PetLocalPN107();
    if (pn107) *(uintptr_t *)(pn107 + 0x100) = 0;
    LOGI("[Pet107] cleared kept pets: %d", destroyed107);
}

static void MenuGame()
{
    auto avail = ImGui::GetContentRegionAvail();
    VelCardBegin89("System");
    if (VelSliderFloat89("Ticks", &TickPerFrame, 1.0f, 10.0f))
        ((void (*)(float))(libaddress + RVA_Time_set_timeScale))(TickPerFrame);

    if (VelSliderInt89("Frame Rate", &FrameRate, -1, 120))
        ((void (*)(int))(libaddress + RVA_Application_set_targetFrameRate))(FrameRate);

    VelCardEnd89();
    VelCardBegin89("Account");
    if (ImGui::Button("Unlock ALL: weapons/skins/shop/tank"))
    {
        auto bl_ItemBuy_Type = invoke<Il2CppObject*>(Type_GetType, NULL, API::il2cpp_string_new((std::string(CLS_SHOP_ITEM_BASE) + ", Assembly-CSharp").c_str()));
        if (bl_ItemBuy_Type != NULL)
        {
            Il2CppArraySize* objects = invoke<Il2CppArraySize*>(Resources_FindObjectsOfTypeAll, NULL, bl_ItemBuy_Type);
            if (objects == NULL)
            {
                LOGE("[!] Unlock all features: FindObjectsOfTypeAll failed");
            }
            else
            {

            LOGI("Count: %d", objects->max_length);

            for (size_t i=0;i<objects->max_length;i++)
            {
                uintptr_t bl_ItemBuy = (uintptr_t)objects->vector[i];
                if (!bl_ItemBuy)
                    continue;

                if (ObscuredInt_ObscuredInt != NULL) ObscuredInt_ObscuredInt(bl_ItemBuy + OFF_ShopItem_PriceObscuredInt, 0);

                if (ObscuredBool_ObscuredBool != NULL) ObscuredBool_ObscuredBool(bl_ItemBuy + OFF_ShopItem_OwnedObscuredBool, true);
            }
            }
        }
        // Full category unlock through the live bl_Shop instance (weapons+skins,
        // vehicles/tank, all catalogs) -- FindObjectsOfTypeAll above only covers
        // scene objects, this covers the shop lists themselves.
        uintptr_t bl_ShopInst = ((uintptr_t(*)(void))(libaddress + RVA_BlShop_GetInstance))();
        if (bl_ShopInst)
        {
            UnlockAllShopCategories(bl_ShopInst);
            s_unlockAllArmed91 = true; // [repack91]
            LOGI("[OctoHook] Unlock ALL applied via bl_Shop=%p", (void*)bl_ShopInst);
        }
    }

    if (VelToggle89("Vip account", &Menu.Game.bVipAccount))
    {
        Il2CppObject* localPlayer = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
        if (localPlayer != NULL)
        {
            Il2CppObject* hashtable = *(Il2CppObject**)((uintptr_t)localPlayer + OFF_PhotonPlayer_CustomProperties);
            invoke<Il2CppObject*>(Hashtable_set_Item, hashtable, API::il2cpp_string_new("s"), API::il2cpp_value_box(Byte, &Menu.Game.bVipAccount));

            SetPlayerHashtable(localPlayer, hashtable);
        }
    }

    VelToggle89("Platform changer", &Menu.Game.bPlatformSpoof); // [repack121] ext Device Spoof
    if (Menu.Game.bPlatformSpoof)
    {
        const char* plats121[] = {"Android", "IPhone", "Windows", "None"};
        ImGui::Combo("Platform", &Menu.Game.iPlatform121, plats121, 4); // [repack121] applied by main-thread tick
    }
    VelToggle89("Device ID: t.me/octohookv2", &Menu.Game.bDeviceIdSpoof); // [repack122]

    VelCardEnd89();
    VelCardBegin89("Room");
    VelToggle89("Unlock all room", &Menu.Game.bUnlockRoom);
    VelToggle89("InApp Spoof + Unlock ALL (weapons/shop)", &Menu.Game.bInAppSpoof); // [repack112][repack113]
    VelToggle89("Spam Chat (t.me/octohookv2)", &Menu.Game.bSpamChat115); // [repack115]
    if (Menu.Game.bSpamChat115)
        VelSliderFloat89("Spam CD", &Menu.Game.fSpamCD115, 0.1f, 5.0f, "%.2f s"); // [repack115]
    if (ImGui::Button("Steal Host")) // [repack115] ext StealHost: room prop "h" := my "a" prop
    {
        Il2CppObject *localPlayer115 = invoke<Il2CppObject *>(PhotonNetwork_get_LocalPlayer, NULL);
        if (localPlayer115 != NULL)
            SetCurrentRoomHost((uintptr_t)localPlayer115);
        else
            LOGI("[StealHost115] no local player (not in room?)");
    }
    if (ImGui::Button("Kick All Players")) // [repack115] ext KickAllChat
        _OctoKickAll115();
    VelToggle89("Anti Kicked", &Menu.Game.bAntiKicked);
    VelToggle89("Photon Protect", &Menu.Game.bPhotonProtect);
    VelToggle89("Spawn Hack (no spawn delay)", &Menu.Game.bSpawnHack);
    if (Menu.Game.bSpawnHack)
        VelSliderInt89("  props per spawn", &Menu.Game.iSpawnCount138, 1, 20); // [cam138]
    VelToggle89("Spin Bot (model only)", &Menu.Game.bSpinBot); // [repack65]
    if (Menu.Game.bSpinBot)
        VelSliderFloat89("Spin speed", &Menu.Game.fSpinSpeed, 30.0f, 1440.0f, "%.0f deg/s");
    VelToggle89("Rope Requiem (infinite range)", &Menu.Game.bRopeRequiem); // [repack92][repack94]
    if (Menu.Game.bRopeRequiem)
        VelSliderFloat89("Rope range", &Menu.Game.fRopeRange94, 100.0f, 5000.0f, "%.0f m");
    VelToggle89("Inf Jump", &Menu.Game.bInfJump); // [repack65]
    VelToggle89("Custom Sky Color", &Menu.Game.bSkyColor); // [repack65]
    if (Menu.Game.bSkyColor)
        ImGui::ColorEdit3("Sky color", Menu.Game.skyColor);
    VelCardEnd89();
    VelCardBegin89("Actions");
    if (ImGui::Button("Delete All Props + Vehicles (Photon)", ImVec2(avail.x, 0.0f))) // [repack67]
        DeleteAllPropsVehicles67();
    if (ImGui::Button("Unfreeze All Props (network)", ImVec2(avail.x, 0.0f))) // [repack106]
        UnfreezeAllProps106();
    // [repack78] help text removed at user request

    // [repack78] help text removed at user request

    // [repack62] No Chat CD now lives in the native in-game chat (sender hook)
    VelToggle89("No Chat CD (in-game chat)", &Menu.Game.bNoChatCD);

    if (ImGui::Button("Steal Host (Hijack Room v2.2)", ImVec2(avail.x, 0.0f))) // [repack115] renamed
    {
        Il2CppObject* localPlayer = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
        if (localPlayer != NULL)
            SetCurrentRoomHost((uintptr_t)localPlayer);
    }

    auto buttonsize = ImVec2(avail.x, 0.0f);

    VelCardEnd89();
    VelCardBegin89("Room Hack"); // [repack104]
    VelToggle89("Can Build (props)", &Menu.Game.bRhBuild);
    VelToggle89("Can Spawn Vehicle", &Menu.Game.bRhVehicle);
    VelToggle89("Can Double Jump", &Menu.Game.bRhDJump);
    VelToggle89("Can Save Map", &Menu.Game.bRhSaveMap);
    VelToggle89("Can Attack", &Menu.Game.bRhAttack);
    VelToggle89("Can Spawn NPC (agressive)", &Menu.Game.bRhNpc);
    VelToggle89("Private Bypass (others props)", &Menu.Game.bPrivateBypass); // [repack105]
    VelCardEnd89();
    VelCardBegin89("Props");
    if (ImGui::Button("Unfreeze All Props (network)", buttonsize)) // [repack106]
        UnfreezeAllProps106();
    if (ImGui::Button("Destroy All Vehicle", buttonsize))
    {
        for (auto& Transport : s_VehicleList)
        {
            uintptr_t pvCache = *(uintptr_t*)(Transport + OFF_PvCache);

            auto transform = invoke<Il2CppObject*>(Component_get_transform, (Il2CppObject*)Transport);

            auto position = invoke<Il2CppObject*>(Transform_get_position, transform);

            auto arr = (Il2CppArraySize*)API::il2cpp_array_new(Object_class, 2);

            float value = 9000.0f;

            Il2CppObject** parameters = (Il2CppObject**)arr->vector;
            parameters[0] = API::il2cpp_value_box(Single_class, &value);
            parameters[1] = position;

            PhotonView_RPC(pvCache, API::il2cpp_string_new("RPCTakeDamage"), 0, arr);
        }
    }

    if (ImGui::Button("Remove All Props", buttonsize))
    {
        Il2CppArraySize* items = ((Il2CppArraySize*(*)(Il2CppString*))(libaddress + RVA_GameObject_FindGameObjectsWithTag))(API::il2cpp_string_new("Item"));

        Il2CppObject** vector = (Il2CppObject**)items->vector;
        for (size_t i=0;i<items->max_length;i++)
        {
            Il2CppObject* gameObject = vector[i];

            invoke<Il2CppObject*>(Object_Destroy, NULL, gameObject);
        }
    }
    VelCardEnd89();
    VelCardBegin89("Pets"); // [repack107]
    VelToggle89("Keep all pets (prev not destroyed)", &Menu.Game.bPetKeepAll);
    VelSliderInt89("Repeats per click", &Menu.Game.iPetRepeat, 1, 10);
    {
        static int s_petAuto107 = 0;
        if (s_petNames107.empty() && ++s_petAuto107 >= 240) { s_petAuto107 = 0; _PetRefreshList107(); }
    }
    if (ImGui::Button("Refresh pet list", ImVec2(avail.x, 0.0f)))
        _PetRefreshList107();
    if (ImGui::Button("Spawn ALL pets", ImVec2(avail.x, 0.0f))) // [repack107]
    {
        for (auto &nm107 : s_petNames107) _PetSpawnMany107(nm107, Menu.Game.iPetRepeat);
    }
    for (size_t pi107 = 0; pi107 < s_petNames107.size() && pi107 < 40; pi107++)
    {
        ImGui::PushID((int)pi107);
        std::string lbl107 = "Spawn: " + s_petNames107[pi107];
        if (ImGui::Button(lbl107.c_str(), ImVec2(avail.x, 0.0f)))
            _PetSpawnMany107(s_petNames107[pi107], Menu.Game.iPetRepeat);
        ImGui::PopID();
    }
    if (ImGui::Button("Destroy my kept pets", ImVec2(avail.x, 0.0f))) // [repack107]
        _PetClearKept107();
    VelCardEnd89();
}

static void MenuPlayer()
{
    auto avail = ImGui::GetContentRegionAvail();
    VelCardBegin89("local model");
    VelToggle89("tung tung sahur", &Menu.Player.bTung163);
    if (Menu.Player.bTung163)
    {
        VelToggle89("hide my model", &Menu.Player.bTungHide163);
        VelSliderFloat89("size", &Menu.Player.fTungSize163, 0.4f, 2.5f, "%.2f");
        ImGui::TextWrapped("client-side only: real mesh swap on your player, nobody else sees it");
    }
    VelCardEnd89();

    VelCardBegin89("Player");
    if (ImGui::Button("Test"))
    {
        Il2CppArraySize* items = ((Il2CppArraySize*(*)(Il2CppString*))(libaddress + RVA_GameObject_FindGameObjectsWithTag))(API::il2cpp_string_new("Item"));

        Il2CppObject** vector = (Il2CppObject**)items->vector;
        for (size_t i=0;i<items->max_length;i++)
        {
            Il2CppObject* gameObject = vector[i];

            invoke<Il2CppObject*>(Object_Destroy, NULL, gameObject);
        }

        /*
        uintptr_t bl_Shop = ((uintptr_t(*)(void))(libaddress + RVA_BlShop_GetInstance))();
        if (bl_Shop)
        {
            uintptr_t m_ResourcesPlayerSkin = *(uintptr_t*)(bl_Shop + 0x19c);
            if (m_ResourcesPlayerSkin)
            {
                List* m_PlayerSkins = *(List**)(m_ResourcesPlayerSkin + 0x10);

                LOGI("Skins: %d", m_PlayerSkins->size);

                Il2CppObject** vector = (Il2CppObject**)m_PlayerSkins->items->vector;
                for (size_t i=0;i<m_PlayerSkins->size;i++)
                {
                    Il2CppObject* PlayerSkins = vector[i];

                    Il2CppString* nameID = *(Il2CppString**)((uintptr_t)PlayerSkins + 0x8);

                    int numberID = *(int*)((uintptr_t)PlayerSkins + 0x14);

                    CryptoBool_CryptoBool((uintptr_t)PlayerSkins + 0x21, true);
                    *(Il2CppString**)((uintptr_t)PlayerSkins + 0x28) = il2cpp_string_new("");

                    // *(int*)((uintptr_t)PlayerSkins + 0x2c) = 0;

                    LOGI("Name: %s, %d", nameID != NULL ? to_string(nameID).c_str() : "null", numberID);
                }
            }
        }
        */

        /* Work but don't can set
        uintptr_t instance = ((uintptr_t(*)(void))(libaddress + RVA_PlayerCanvas_GetInstance))();
        if (instance)
        {
            // ((void(*)(uintptr_t, bool))(libaddress + _RelOff(0xC2B2AE3D2664E22FULL)))(instance, true);

            uintptr_t m_PlayerSkinPanel = *(uintptr_t*)(instance + 0x158);

            ((void(*)(uintptr_t, uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2664A4F7ULL)))(instance, m_PlayerSkinPanel);

            m_PlayerSkinPanel = *(uintptr_t*)(instance + 0x160);
            ((void(*)(uintptr_t, uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2664A4F7ULL)))(instance, m_PlayerSkinPanel);

            m_PlayerSkinPanel = *(uintptr_t*)(instance + 0x15c);
            ((void(*)(uintptr_t, uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2664A4F7ULL)))(instance, m_PlayerSkinPanel);
            m_PlayerSkinPanel = *(uintptr_t*)(instance + 0x15c);
            ((void(*)(uintptr_t, uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2664A4F7ULL)))(instance, m_PlayerSkinPanel);
        }
        */
    }

    if (s_PlayerNetworkLocalPlayer && VelToggle89("God Mode v3.6", &Menu.Player.bGodMod))
    {
        // repack52: local health cached by PlayerHealth.Awake / damage hooks
        // (PlayerSetup+0x60 is a Vector3 field, NOT health - repack51 bug)
        LOGI("[Fix] GodMode toggle on=%d cachedHealth=%p", (int)Menu.Player.bGodMod, (void*)s_localPlayerHealth);
        if (s_localPlayerHealth != NULL && ObscuredBool_ObscuredBool != NULL)
            ObscuredBool_ObscuredBool(s_localPlayerHealth + OFF_PlayerHealth_GodModeBool, !Menu.Player.bGodMod);
    }

    if (VelToggle89("Ghost Mode v2", &Menu.Player.bGhostMode))
        Menu.Player.bGhostModeChange = true;

    if (VelSliderInt89("Skin ID", &Menu.Player.skinID, 0, 3000)) // [repack110] slider (was InputInt)
    {
        Il2CppObject* localPlayer = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
        if (localPlayer != NULL)
            SetPlayerSkin(localPlayer, static_cast<int16_t>(Menu.Player.skinID));

        uintptr_t BaseManager = ((uintptr_t(*)(void))(libaddress + RVA_BossManager_GetInstance))();
        if (BaseManager)
            if (ObscuredInt_ObscuredInt != NULL) ObscuredInt_ObscuredInt(BaseManager + OFF_BaseManager_SkinObscuredInt, Menu.Player.skinID);
    }

    // [repack110] hat / backpack / weapon-in-hand ID sliders (Player section)
    if (VelSliderInt89("Hat ID", &Menu.Player.hatID, 0, 255))
        _OctoSetPlayerByteProp110("pHs", (uint8_t)Menu.Player.hatID);

    VelToggle89("FOV Hack", &Menu.Player.bFovHack); // [repack117]
    if (Menu.Player.bFovHack)
        VelSliderFloat89("FOV", &Menu.Player.fFov, 40.0f, 170.0f, "%.0f"); // [repack117]
    VelToggle89("Free Fly", &Menu.Player.bFly); // [repack119][repack125] renamed
    if (Menu.Player.bFly)
        VelSliderFloat89("Free Fly speed", &Menu.Player.fFlySpeed, 1.0f, 100.0f, "%.0f m/s"); // [repack125]

    VelSliderFloat89("Speed", &Menu.Player.speed, 0.0f, 500.0f);
    VelCardEnd89();
}

static long long getTimestamp()
{
    auto agora = std::chrono::system_clock::now();
    return std::chrono::duration_cast<std::chrono::seconds>(
        agora.time_since_epoch()
    ).count();
}


struct ObscuredShort 
{
	int16_t currentCryptoKey; // 0x8
	int16_t hiddenValue; // 0xa
	bool inited; // 0xc
	int16_t fakeValue; // 0xe
	bool fakeValueActive; // 0x10
};

static void MenuEnemy()
{
    auto avail = ImGui::GetContentRegionAvail();
    /*
    ApiEndpoint: /Client/ExecuteCloudScript
    FullURL: https://DCA21.playfabapi.com/Client/ExecuteCloudScript?sdk=UnitySDK-2.69.190625
    JsonResponse: {"code":200,"status":"OK","data":{"FunctionName":"AddCurrencyMoney","Revision":334,"FunctionResult":{"msValue":"Give"},"Logs":[],"ExecutionTimeSeconds":0.0676837,"ProcessorTimeSeconds":0.001691,"MemoryConsumedBytes":3256,"APIRequestsIssued":3,"HttpRequestsIssued":0}}
    */

    VelCardBegin89("Enemy");
    VelSliderFloat89("Radius damage", &Menu.enemy.radius, 0.0f, 10.0f);

    VelCardEnd89();
    VelCardBegin89("Players");
    // [repack111] teleport-only player list (skin-per-player removed per user request)
    {
        Il2CppArraySize* players = invoke<Il2CppArraySize*>(PhotonNetwork_get_PlayerList, NULL);
        if (players && players->vector)
        {
            Il2CppObject** vector = (Il2CppObject**)players->vector;
            for (size_t i = 0; i < players->max_length; i++)
            {
                Il2CppObject* player = vector[i];
                if (!player || *(bool*)((uintptr_t)player + OFF_PhotonPlayer_IsLocal))
                    continue;
                int actor = *(int*)((uintptr_t)player + OFF_PhotonPlayer_ActorNumber);
                std::string nickName = to_string(*(Il2CppString**)((uintptr_t)player + OFF_PhotonPlayer_NickName));
                ImGui::PushID(actor);
                ImGui::Text("%s (#%d)", nickName.c_str(), actor);
                ImGui::SameLine();
                if (ImGui::Button("Teleport"))
                    TeleportLocalToPlayer(player); // [repack64]
                ImGui::PopID();
            }
        }
    }
    VelCardEnd89();
    VelCardBegin89("Combat");
    // [repack62] Admin Spoof moved into the in-game server menu player cards
    VelToggle89("Admin Spoof (server menu)", &Menu.Game.bAdminSpoof);

    VelToggle89("Aim Kill", &Menu.enemy.bAimKill);
    VelToggle89("Lock Player In Chair", &Menu.enemy.bLockPlayerInChair);
    VelCardEnd89();
}

static void MenuEsp()
{
    VelCardBegin89("ESP");
    VelToggle89("Line", &Menu.esp.line);
    VelToggle89("Box", &Menu.esp.box); // [repack79]
    if (Menu.esp.box)
        VelToggle89("Name + Distance", &Menu.esp.nameDist); // [repack79]
    VelToggle89("Target", &Menu.esp.target);
    VelToggle89("Jump Wave", &Menu.esp.jumpWave); // [repack90]
    VelCardEnd89();
}

static void MenuTank()
{
    VelCardBegin89("Tank");
    ImGui::TextWrapped("Vehicles unlock auto in shop (Game tab)."); // [repack119]
    VelToggle89("Car God Mode", &Menu.tank.bCarGod);
    VelCardEnd89();
}


// ---- [music127] custom MainMenu music: config + Settings tab ----
static std::string g_octoMusicPath;
static bool g_octoMusicCfgLoaded = false;
static const char* kOctoMusicCfgPath = "/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook/octomusic.cfg";
static void OctoMusicLoadCfgOnce()
{
    if (g_octoMusicCfgLoaded) return;
    g_octoMusicCfgLoaded = true;
    FILE* f = fopen(kOctoMusicCfgPath, "r");
    if (!f) return;
    char buf[1024];
    while (fgets(buf, sizeof(buf), f))
    {
        if (strncmp(buf, "enabled=", 8) == 0) Menu.Game.bMainMenuMusic = (atoi(buf + 8) != 0);
        else if (strncmp(buf, "path=", 5) == 0)
        {
            std::string v = buf + 5;
            while (!v.empty() && (v.back() == '\n' || v.back() == '\r')) v.pop_back();
            g_octoMusicPath = v;
        }
    }
    fclose(f);
    LOGI("[Music] cfg loaded enabled=%d path=%s", (int)Menu.Game.bMainMenuMusic, g_octoMusicPath.c_str());
}
static void OctoMusicSaveCfg()
{
    mkdir("/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook", 0775);
    FILE* f = fopen(kOctoMusicCfgPath, "w");
    if (!f) return;
    fprintf(f, "enabled=%d\npath=%s\n", Menu.Game.bMainMenuMusic ? 1 : 0, g_octoMusicPath.c_str());
    fclose(f);
}
static bool OctoMusicIsAudioFile(const char* name)
{
    const char* exts[] = {".mp3", ".ogg", ".wav", ".m4a", ".aac", ".flac"};
    size_t len = strlen(name);
    for (const char* e : exts)
    {
        size_t el = strlen(e);
        if (len > el)
        {
            const char* suffix = name + len - el;
            bool eq = true;
            for (size_t i = 0; i < el; i++)
                if (tolower((unsigned char)suffix[i]) != e[i]) { eq = false; break; }
            if (eq) return true;
        }
    }
    return false;
}
static void MenuPremium141()
{
    if (!g_premInit141) { g_premInit141 = true; _Prem141Load(); }
    if (!g_prem141)
    {
        VelCardBegin89("Premium - locked"); // [cam141]
        ImGui::TextWrapped("This tab needs a Premium key.");
        ImGui::PushItemWidth(ImGui::GetContentRegionAvail().x * 0.72f);
        ImGui::InputText("##premkeytab141", g_premKey141, sizeof(g_premKey141));
        ImGui::PopItemWidth();
        if (ImGui::Button("Activate key")) _Prem141StartActivate();
        ImGui::SameLine();
        if (ImGui::Button("Paste")) _Prem142ApplyClipboard(); // [cam142]
        if (g_premState141 == 1) ImGui::TextDisabled("activating...");
        else if (g_premState141 == 2) ImGui::TextWrapped("%s", g_premMsg141);
        VelCardEnd89();
        return;
    }

    VelCardBegin89("Break Players"); // [cam141] moved from Room
    VelToggle89("Break Players", &Menu.Game.bBreakPlayers); // [cam137]
    if (Menu.Game.bBreakPlayers)
    {
        VelToggle89("  Break All Players", &Menu.Game.bBreakAllPlayers); // [cam137]
        VelToggle89("  broadcast ownership", &Menu.Game.bCamForce131);
        VelToggle89("  look at me (RPC, WIP)", &Menu.Game.bLookAtMe137); // [cam137]
        VelToggle89("  break chat", &Menu.Game.bBreakChat138);            // [cam138]
        VelToggle89("  break anim/RPC", &Menu.Game.bBreakAnim138);        // [cam138]
        VelToggle89("  break lag (event flood)", &Menu.Game.bBreakLag138); // [cam138] gamble
        VelToggle89("  destroy their props (Photon)", &Menu.Game.bDestroyTheir144); // [cam144]
        VelToggle89("  room chaos (lobby)", &Menu.Game.bRoomChaos144);              // [cam144]
        ImGui::Text("[Bt] players=%zu targets=%d claimed=%d me=%d", s_PlayersList.size(), g_bt146Targets, g_bt146Claimed, _MyActor146()); // [cam146]
        if (!Menu.Game.bBreakAllPlayers)
            _Bt137DrawTargets137(); // [cam137] per-player selection
    }
    VelCardEnd89();

    VelCardBegin89("Server Lag (object spam)"); // [cam141] moved from Room
    VelCardBegin89("Create server"); // [cam151]
    ImGui::PushItemWidth(230.0f * g_velS89);
    ImGui::InputText("name", g_roomName151, sizeof(g_roomName151));
    ImGui::InputText("password", g_roomPass151, sizeof(g_roomPass151));
    ImGui::PopItemWidth();
    VelToggle89("region RU", &g_forceRu151);
    if (ImGui::Button("Create server (my name)"))
        _CreateRoom151();
    ImGui::TextDisabled(g_createGame151 ? "create-game screen captured" : "open Play screen once first");
    VelCardEnd89();

    VelToggle89("Server Lag (object spam)", &Menu.Game.bLagSpam139); // [cam144] one knob only
    if (Menu.Game.bLagSpam139)
    {
        VelSliderFloat89("  interval", &Menu.Game.fLagInterval144, 1.0f, 30.0f, "%.1f s"); // [cam144]
        VelToggle89("  also at me (solo test)", &Menu.Game.bLagAtMe146);                    // [cam146]
        ImGui::Text("[Lag] players=%zu ids=%zu npcIds=%zu prefabs=%zu last=%d total=%d", s_PlayersList.size(), s_ids147.size(), s_npcIds147.size(), s_ok139.size(), g_spam146Last, g_spam146Total); // [cam147]
        ImGui::TextDisabled("ids come from the game catalogs (Class908 +0x20) and live props");
        if (ImGui::Button("  refresh ids"))                                                // [cam148]
            _Ids148Refresh();
        ImGui::SameLine();
        if (ImGui::Button("  dump names to log"))                                          // [cam150]
        {
            int n150 = 0;
            for (auto &kv150 : s_name150)
            {
                if (n150++ >= 260) break;
                LOGI("[Lag150] id=%d name=%s", (int)kv150.first, kv150.second.c_str());
            }
            LOGI("[Lag150] dumped %d names (of %zu)", n150, s_name150.size());
        }
        ImGui::SameLine();
        if (ImGui::Button("  burst now"))                                                   // [cam146]
            _Spam139Burst();
        ImGui::SameLine();
        if (ImGui::Button("  cleanup"))                                                     // [cam139]
            _Spam139Cleanup();
        if (ImGui::Button("  NPC sweep 1..30 (master)"))                                    // [cam150]
        {
            for (int nid150 = 1; nid150 <= 30; nid150++)
            {
                if (!s_PlayerNetworkLocalPlayer) break;
                Vector3 pp150 = _Spam144FrontOf(s_PlayerNetworkLocalPlayer, 3.0f);
                bool ok150 = _Spawn147Npc((int16_t)nid150, pp150, Quaternion{0, 0, 0, 1});
                LOGI("[Lag150] npc sweep id=%d called=%d", nid150, ok150 ? 1 : 0);
                std::this_thread::sleep_for(std::chrono::milliseconds(120));
            }
        }
    }
    VelToggle89("objects chase players", &Menu.Game.bLagChase139); // [cam139]
    VelCardEnd89();

    VelCardBegin89("Premium info");
    ImGui::TextWrapped("key: %s", g_premKey141);
    ImGui::TextWrapped("days left: %d", g_premDays141);
    VelCardEnd89();
}

static void MenuSettings()
{
    // [cam162] menu settings only (audio player removed)
    VelCardBegin89("interface");
    VelSliderFloat89("menu scale", &g_scaleMul157, 0.75f, 1.45f, "%.2f");
    VelSliderFloat89("accent r", &g_celAcc157.x, 0.0f, 1.0f, "%.2f");
    VelSliderFloat89("accent g", &g_celAcc157.y, 0.0f, 1.0f, "%.2f");
    VelSliderFloat89("accent b", &g_celAcc157.z, 0.0f, 1.0f, "%.2f");
    if (ImGui::Button("reset accent", ImVec2(ImGui::GetContentRegionAvail().x, 0.0f)))
        g_celAcc157 = ImVec4(188.0f / 255.0f, 130.0f / 255.0f, 187.0f / 255.0f, 1.0f);
    VelCardEnd89();

    VelCardBegin89("watermark");
    VelToggle89("show pill", &g_celWmOn157);
    bool fFps = (g_celWmElems157 & 1) != 0;
    if (VelToggle89("fps", &fFps)) g_celWmElems157 ^= 1;
    bool fPl = (g_celWmElems157 & 2) != 0;
    if (VelToggle89("players", &fPl)) g_celWmElems157 ^= 2;
    bool fCl = (g_celWmElems157 & 4) != 0;
    if (VelToggle89("clock", &fCl)) g_celWmElems157 ^= 4;
    ImGui::TextWrapped("drag the pill anywhere on screen");
    VelCardEnd89();

    VelCardBegin89("key");
    if (g_prem141)
        ImGui::TextWrapped("premium: %s", g_premMsg141[0] ? g_premMsg141 : "active");
    else
        ImGui::TextWrapped("free build - enter a key on the premium tab to unlock it");
    VelCardEnd89();
}

static bool bShowInfo = true;

static void ShowInfo(bool* p_open)
{
    ImGuiViewport* viewport = ImGui::GetMainViewport();
    ImVec2 size = ImVec2(600.0f, 300.0f);
    ImVec2 pos = ImVec2(viewport->Pos.x + (viewport->Size.x - size.x) * 0.5f, 
                        viewport->Pos.y + (viewport->Size.y - size.y) * 0.5f);

    ImGui::SetNextWindowPos(pos, ImGuiCond_Appearing);
    ImGui::SetNextWindowSize(size);

    ImGuiWindowFlags flags = ImGuiWindowFlags_NoMove | 
                             ImGuiWindowFlags_NoResize | 
                             ImGuiWindowFlags_NoCollapse | 
                             ImGuiWindowFlags_AlwaysAutoResize;

    if (ImGui::Begin("OctoHook 1.9.66 - Changelog / Update Info", p_open, flags))
    {
        ImGui::TextColored(ImVec4(1.0f, 1.0f, 1.0f, 1.0f), "Latest Changes:");
        ImGui::Separator();
        
        ImGui::BulletText("Fixed crash in load");
        ImGui::BulletText("Refactored code");
        ImGui::BulletText("New features added");
        ImGui::BulletText("Some features that were not added to the menu are enabled by default.");

        ImGui::Spacing();
        ImGui::Separator();

        float windowWidth = ImGui::GetWindowSize().x;
        float buttonWidth = 100.0f;
        ImGui::SetCursorPosX((windowWidth - buttonWidth) * 0.5f);
        
        if (ImGui::Button("Close", ImVec2(buttonWidth, 0)))
        {
            if (p_open) *p_open = false;
        }
    }
    ImGui::End();
}

struct Kaaba {
    bool opened = false;
    float animation_progress = 0.0f; 
    float swipe_start_y = 0.0f;
    bool is_swiping = false;
} Ummah;


// [repack89] Velocity-style window: glass panel, icon rail, topbar, cards.
// Design space 700x450 (gap 8, rail 42, topbar 35) scaled by g_velS89.
static void _MenuMain152()
{
    float S = g_velS89;

    VelCardBegin89("server");
    ImGui::Text("name      %s", kRoomName152);
    ImGui::Text("password  %s", kRoomPass152);
    ImGui::Text("players   1/1");
    ImGui::Spacing();
    VelSliderInt89("servers", &g_srvCount152, 1, 10, "%d");
    ImGui::PushItemWidth(200.0f * S);
    ImGui::Combo("region", &g_regionIdx152, kRegions152, kRegionCount152);
    ImGui::PopItemWidth();
    ImGui::Spacing();
    if (ImGui::Button("create & hold servers", ImVec2(-1.0f, 34.0f * S)))
        _OctoTool152Start();
    if (g_bots153N > 0 || g_bots153Run)
    {
        if (ImGui::Button("stop all", ImVec2(-1.0f, 26.0f * S)))
            _OctoTool152Stop();
    }
    ImGui::Spacing();
    ImGui::Text("[hosts]   %d live / %d requested", g_bots153Ok, g_srvCount152);
    ImGui::Text("[queue]   %s", g_q152Msg152);
    VelCardEnd89();

    VelCardBegin89("servers");
    for (int i = 0; i < g_bots153N; i++)
    {
        static const char *st153[] = {"-", "connecting", "creating", "in room", "failed"};
        int st = g_bots153State[i];
        ImGui::Text("server %d  %s", i + 1, st >= 0 && st <= 4 ? st153[st] : "?");
    }
    if (g_bots153N == 0)
        ImGui::TextDisabled("press create & hold servers");
    VelCardEnd89();

    int rooms155 = 0;
    { std::lock_guard<std::mutex> lk(g_rooms155Mx); rooms155 = (int)g_rooms155.size(); }
    VelCardBegin89("lobby cleaner");
    ImGui::Text("servers in list: %d", rooms155);
    if (ImGui::Button("hide all servers (everyone)", ImVec2(-1.0f, 32.0f * S)))
        _HideStart155();
    if (g_hide155Run)
    {
        if (ImGui::Button("stop cleaning", ImVec2(-1.0f, 24.0f * S)))
            _HideStop155();
    }
    ImGui::Text("[hide] %s", g_hide155Msg);
    if (rooms155 == 0)
        ImGui::TextDisabled("open the server browser once so the list is captured");
    VelCardEnd89();

    VelCardBegin89("notes");
    ImGui::TextWrapped("press create once: every server is hosted by its own photon client inside the mod, "
                       "max 1 player, locked with the password above, and they all stay in the browser "
                       "while the app is running.");
    VelCardEnd89();
}

static void VelDraw89()
{
    ImGuiIO& io = ImGui::GetIO();
    float S = g_velS89;
    const float gap = 8.0f * S, side = 42.0f * S, bar = 35.0f * S;
    const float winW = 700.0f * S, winH = 450.0f * S;
    const float bodyX = 2.0f * gap + side, bodyY = 2.0f * gap + bar;
    const float bodyW = winW - bodyX - gap, bodyH = winH - bodyY - gap;
    const char* pageNames89[] = {"main"};
    const int pageCount89 = (int)(sizeof(pageNames89) / sizeof(pageNames89[0]));
    static int s_page89 = 0;
    static bool s_open89 = true;
    static bool s_placed89 = false;
    static ImVec2 s_winPos89(-1000000.0f, -1000000.0f);
    if (s_page89 >= pageCount89) s_page89 = 0;
    OctoMusicTick(); // [music127]

    // [cam141] key gate: nothing but the activation dialog until a key is
    // entered or the user picks the free build.
    if (!g_tool152 && !g_prem141 && !g_premNoKey141)
    {
        VelKeyDialog141();
        return;
    }

    if (!s_open89)
    {
        ImGui::SetNextWindowPos(ImVec2(io.DisplaySize.x * 0.5f, 10.0f * S), ImGuiCond_Always, ImVec2(0.5f, 0.0f)); // [repack101] collapsed button centered at top
        ImGui::PushStyleVar(ImGuiStyleVar_FrameRounding, 20.0f * S);
        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(16.0f * S, 9.0f * S));
        ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(0.0f, 0.0f));
        ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0, 0, 0, 0));
        ImGui::PushStyleColor(ImGuiCol_Button, ImGui::GetColorU32(g_velAccent89));
        ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImGui::GetColorU32(g_velAccent89));
        ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImGui::GetColorU32(g_velAccent89));
        ImGui::PushStyleColor(ImGuiCol_Text, ImGui::GetColorU32(g_velDark89));
        ImGui::Begin("##velreopen89", nullptr, ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_AlwaysAutoResize | ImGuiWindowFlags_NoSavedSettings | ImGuiWindowFlags_NoMove | ImGuiWindowFlags_NoBackground);
        if (ImGui::Button("OctoHook")) s_open89 = true;
        ImGui::End();
        ImGui::PopStyleColor(5);
        ImGui::PopStyleVar(3);
        return;
    }

    ImU32 cardBg = g_velCardBg89;
    ImGui::PushStyleVar(ImGuiStyleVar_WindowRounding, 12.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_ChildRounding, 10.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_FrameRounding, 5.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_PopupRounding, 8.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowBorderSize, 0.0f);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(10.0f * S, 10.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(8.0f * S, 8.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(7.0f * S, 3.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_ScrollbarSize, 14.0f * S); // [repack99] standard ImGui scrollbar
    ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0, 0, 0, 0));
    ImGui::PushStyleColor(ImGuiCol_ChildBg, ImGui::GetColorU32(cardBg));
    ImGui::PushStyleColor(ImGuiCol_PopupBg, ImGui::GetColorU32(g_velElev89));
    ImGui::PushStyleColor(ImGuiCol_Text, ImGui::GetColorU32(g_velText89));
    ImGui::PushStyleColor(ImGuiCol_TextDisabled, ImGui::GetColorU32(g_velDim89));
    ImGui::PushStyleColor(ImGuiCol_Border, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 40)));
    ImGui::PushStyleColor(ImGuiCol_FrameBg, ImGui::GetColorU32(cardBg));
    ImGui::PushStyleColor(ImGuiCol_FrameBgHovered, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 27)));
    ImGui::PushStyleColor(ImGuiCol_FrameBgActive, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 41)));
    ImGui::PushStyleColor(ImGuiCol_Button, ImGui::GetColorU32(cardBg));
    ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 32)));
    ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 65)));
    ImGui::PushStyleColor(ImGuiCol_Header, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 42)));
    ImGui::PushStyleColor(ImGuiCol_HeaderHovered, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 28)));
    ImGui::PushStyleColor(ImGuiCol_HeaderActive, ImGui::GetColorU32(VelAlpha89(g_velAccent89, 65)));
    ImGui::PushStyleColor(ImGuiCol_CheckMark, ImGui::GetColorU32(g_velAccent89));
    ImGui::PushStyleColor(ImGuiCol_SliderGrab, ImGui::GetColorU32(g_velAccent89));

    ImGui::SetNextWindowSize(ImVec2(winW, winH), ImGuiCond_Always);
    if (!s_placed89)
    {
        const ImGuiViewport* vp89 = ImGui::GetMainViewport();
        ImGui::SetNextWindowPos(vp89->GetCenter(), ImGuiCond_Always, ImVec2(0.5f, 0.5f));
        s_placed89 = true;
    }
    else if (s_winPos89.x > -100000.0f && (s_winPos89.x < -winW * 0.5f || s_winPos89.y < -winH * 0.5f || s_winPos89.x > io.DisplaySize.x - 40.0f * S || s_winPos89.y > io.DisplaySize.y - 40.0f * S))
    {
        const ImGuiViewport* vp89 = ImGui::GetMainViewport();
        ImGui::SetNextWindowPos(vp89->GetCenter(), ImGuiCond_Always, ImVec2(0.5f, 0.5f));
    }
    if (ImGui::Begin("##velocity89", nullptr, ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoSavedSettings | ImGuiWindowFlags_NoScrollWithMouse))
    {
        ImGui::SetWindowFontScale(S * 0.5f); // Velocity font metrics: 16 design units * S
        ImVec2 p = ImGui::GetWindowPos();
        s_winPos89 = p;
        ImDrawList* dl = ImGui::GetWindowDrawList();
        dl->AddRectFilled(p, ImVec2(p.x + winW, p.y + winH), g_velElev89, 12.0f * S);
        dl->AddRect(p, ImVec2(p.x + winW, p.y + winH), VelAlpha89(g_velAccent89, 55), 12.0f * S, 0, 1.5f);

        // touch drag-scroll -> synthetic wheel (touch drags never fire ACTION_SCROLL)
        {
            static ImVec2 s_last89(0, 0), s_press89(0, 0);
            static bool s_was89 = false;
            bool down89 = io.MouseDown[0];
            if (down89 && !s_was89) s_press89 = io.MousePos;
            if (down89 && s_was89 && ImGui::IsWindowHovered(ImGuiHoveredFlags_ChildWindows))
            {
                float dy89 = io.MousePos.y - s_last89.y;
                float tot89 = fabsf(io.MousePos.y - s_press89.y);
                if (fabsf(dy89) > 0.5f && (!ImGui::IsAnyItemActive() || tot89 > 44.0f))
                    io.AddMouseWheelEvent(0.0f, -dy89 * 0.045f);
            }
            s_last89 = io.MousePos;
            s_was89 = down89;
        }

        ImVec2 logoMin(p.x + gap, p.y + gap), logoMax(logoMin.x + side, logoMin.y + bar);
        ImVec2 railMin(p.x + gap, p.y + bodyY);
        ImVec2 topMin(p.x + bodyX, p.y + gap);
        ImVec2 utilMin(p.x + winW - gap - bar, p.y + gap);
        auto box89 = [&](ImVec2 mn, float w2, float h2) { dl->AddRectFilled(mn, ImVec2(mn.x + w2, mn.y + h2), cardBg, 10.0f * S); };
        box89(logoMin, side, bar);
        dl->AddRectFilled(ImVec2(logoMin.x + 4.0f * S, logoMin.y + 4.0f * S), ImVec2(logoMax.x - 4.0f * S, logoMax.y - 4.0f * S), g_velAccent89, 8.0f * S);
        {
            ImVec2 ts = ImGui::CalcTextSize("O");
            dl->AddText(ImVec2(logoMin.x + (side - ts.x) * 0.5f, logoMin.y + (bar - ts.y) * 0.5f), g_velDark89, "O");
        }
        box89(railMin, side, bodyH);
        static float s_pageAnim89[7] = {0};
        for (int i = 0; i < pageCount89; i++)
        {
            ImVec2 cell(railMin.x + 3.5f * S, railMin.y + 4.0f * S + 39.0f * S * (float)i);
            ImGui::PushID(9200 + i);
            ImGui::SetCursorScreenPos(cell);
            if (ImGui::InvisibleButton("##velpage", ImVec2(35.0f * S, 35.0f * S))) s_page89 = i;
            bool hov = ImGui::IsItemHovered();
            ImGui::PopID();
            float& an = s_pageAnim89[i];
            float tgt = (s_page89 == i) ? 1.0f : 0.0f;
            float dt2 = io.DeltaTime;
            if (dt2 <= 0.0f || dt2 > 0.25f) dt2 = 0.016f;
            float kk = 13.0f * dt2;
            if (kk > 1.0f) kk = 1.0f;
            an += (tgt - an) * kk;
            if (fabsf(tgt - an) < 0.002f) an = tgt;
            if (an > 0.004f)
                dl->AddRectFilled(cell, ImVec2(cell.x + 35.0f * S, cell.y + 35.0f * S), VelAlpha89(g_velAccent89, (int)(255.0f * an)), 8.0f * S);
            ImU32 tint = (an > 0.45f) ? g_velDark89 : (hov ? g_velAccent89 : g_velDim89);
            VelIcon89(i, ImVec2(cell.x + 17.5f * S, cell.y + 17.5f * S), S, tint);
        }
        {
            float dotPitch = 11.0f * S;
            float dotsX = railMin.x + side * 0.5f;
            float dotsTop = railMin.y + bodyH - 9.0f * S - 5.0f * dotPitch;
            for (int i = 0; i < 5; i++)
            {
                ImVec2 dc(dotsX, dotsTop + dotPitch * (float)i + dotPitch * 0.5f);
                ImGui::PushID(9300 + i);
                ImGui::SetCursorScreenPos(ImVec2(dc.x - 10.0f * S, dc.y - 5.5f * S));
                if (ImGui::InvisibleButton("##veltheme", ImVec2(20.0f * S, 11.0f * S))) Vel89_SetTheme(i);
                float hovd = ImGui::IsItemHovered() ? 1.0f : 0.0f;
                float rr = (3.0f + 0.75f * ((hovd > 0.5f || g_velTheme89 == i) ? 1.0f : 0.0f)) * S;
                ImGui::PopID();
                if (g_velTheme89 == i)
                    dl->AddCircleFilled(dc, rr + 1.25f * S, g_velText89);
                dl->AddCircleFilled(dc, rr, kVelThemes89[i].accent);
            }
        }
        box89(topMin, bodyW - bar - gap, bar);
        box89(utilMin, bar, bar);
        {
            float th = ImGui::GetTextLineHeight();
            dl->AddText(ImVec2(topMin.x + 12.0f * S, topMin.y + (bar - th) * 0.5f), g_velAccent89, pageNames89[s_page89]);
        }
        {
            ImGui::PushID(9400);
            ImGui::SetCursorScreenPos(utilMin);
            if (ImGui::InvisibleButton("##velutil", ImVec2(bar, bar))) s_open89 = false;
            bool hov = ImGui::IsItemHovered();
            ImGui::PopID();
            ImU32 tint = hov ? g_velText89 : g_velDim89;
            float cy = utilMin.y + bar * 0.5f;
            dl->AddLine(ImVec2(utilMin.x + 11.0f * S, cy), ImVec2(utilMin.x + 24.0f * S, cy), tint, 2.0f * S);
        }
        {
            static bool s_drag89 = false;
            static ImVec2 s_dragOff89(0, 0);
            ImVec2 mp = io.MousePos;
            bool inLogo = mp.x >= logoMin.x && mp.x < logoMax.x && mp.y >= logoMin.y && mp.y < logoMax.y;
            if (io.MouseClicked[0] && inLogo) // [repack90] drag by logo only (Velocity-style); topbar drag fought touch scroll
            {
                s_drag89 = true;
                s_dragOff89 = ImVec2(mp.x - p.x, mp.y - p.y);
            }
            if (s_drag89)
            {
                if (!io.MouseDown[0])
                    s_drag89 = false;
                else
                    ImGui::SetWindowPos(ImVec2(mp.x - s_dragOff89.x, mp.y - s_dragOff89.y), ImGuiCond_Always);
            }
        }
        ImGui::SetCursorScreenPos(ImVec2(p.x + bodyX, p.y + bodyY));
        ImGui::PushStyleColor(ImGuiCol_ChildBg, ImVec4(0, 0, 0, 0));
        ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(2.0f * S, 2.0f * S));
        ImGui::BeginChild("VelContent89", ImVec2(bodyW, bodyH), ImGuiChildFlags_None);
        ImGui::PopStyleVar();
        switch (s_page89)
        {
            case 0: _MenuMain152(); break;
#ifndef REL_RELEASE
            case 7:
            {
                // OctoHook repack13: in-mod log viewer (LOGI captured by log.h).
                // Open this tab after pressing guest login and screenshot it.
                std::deque<std::string> lines;
                {
                    std::lock_guard<std::mutex> lk(OctoLogMutex());
                    lines = OctoLogBuf();
                }
                ImGui::Text("ModMenu log, %d lines (auto-scroll to bottom)", (int)lines.size());
                if (ImGui::Button("Clear log"))
                {
                    std::lock_guard<std::mutex> lk(OctoLogMutex());
                    OctoLogBuf().clear();
                }
                if (ImGui::Button("Dump decrypted metadata"))
                {
                    std::string metaPath;
                    if (OctoDumpDecryptedMetadata(metaPath))
                        ImGui::Text("OK: %s", metaPath.c_str());
                    else
                        ImGui::Text("FAILED (see log)");
                }
                if (ImGui::Button("Force guest login"))
                {
                    // ImGui runs on the RENDER thread (eglSwapBuffers hook):
                    // calling il2cpp/game code here stalls the Unity main
                    // thread (repack19 symptom: everything lagged, no crash).
                    // Only queue it; it runs on the main thread from the
                    // Button.Press / IsClientLoggedIn hooks.
                    OctoQueueForceGuest();
                    ImGui::Text("queued: auto-runs in background"); // [repack68]
                }
                ImGui::Text("MP: just press Play in game - login + token automatic"); // [repack68]
                ImGui::BeginChild("OctoLogChild", ImVec2(0, 0), false);
                for (auto &line : lines)
                    ImGui::TextWrapped("%s", line.c_str());
                ImGui::SetScrollHereY(1.0f);
                ImGui::EndChild();
            }
            break;
#endif
            default: break;
        }
        ImGui::EndChild();
        ImGui::PopStyleColor();
    }
    ImGui::End();
    ImGui::PopStyleColor(17); // [repack100] 17 pushes above (scrollbar colors removed in r99)
    ImGui::PopStyleVar(9);
}

#include "cel_assets.h"

// =====================================================================
// [cam159] celerity shell v2: full cam143 page set (weapon/game/player/
// enemy/esp/tank/premium/settings + servers) inside the celerity look.
// =====================================================================

namespace cel157 {

static const ImU32 C_MenuBg    = IM_COL32(18, 18, 18, 255);
static const ImU32 C_SideBg    = IM_COL32(8, 8, 10, 255);
static const ImU32 C_SideStrip = IM_COL32(38, 38, 38, 255);
static const ImU32 C_RowAct    = IM_COL32(36, 36, 36, 200);
static const ImU32 C_RowHov    = IM_COL32(28, 28, 28, 190);

static const float W = 705.0f, H = 500.0f, SB = 180.0f, PAD = 26.0f;

struct CelTab { const char* name; const char* icon; };
static const CelTab k_tabDefs[] = {
    { "weapon",   CEL_CROSS  },
    { "game",     CEL_COG    },
    { "player",   CEL_USER   },
    { "enemy",    CEL_CROSS  },
    { "esp",      CEL_EYE    },
    { "vehicles", CEL_CAR    },
    { "premium",  CEL_STAR   },
    { "settings", CEL_WRENCH },
};
static const int k_tabN = (int)(sizeof(k_tabDefs) / sizeof(k_tabDefs[0]));

static float  g_alpha = 1.0f;
static float  g_s     = 1.3f;
static ImVec2 g_org   = ImVec2(0, 0);
static ImVec2 g_pos   = ImVec2(-1, -1);
static int    g_tab   = 0;
static bool   g_open  = true;
static float  g_openAnim = 0.0f;
static float  g_tabFade  = 1.0f;
static float  g_scr   = 0.0f;
static float  g_scrVel = 0.0f;
static float  g_maxScr = 0.0f;
static bool   g_scrReset = false;
static bool   g_touch = false;
static float  g_tdx = 0.0f, g_tdy = 0.0f;
static bool   g_dragWin = false;
static float  g_wmX = -1.0f, g_wmY = -1.0f;
static bool   g_wmDrag = false;

static inline ImU32 F(ImU32 c)
{
    int a = (int)(((c >> 24) & 0xFF) * g_alpha);
    return (c & 0x00FFFFFF) | ((ImU32)a << 24);
}
static ImFont* RegFont() { return g_celFont157 ? g_celFont157 : ImGui::GetFont(); }
static ImFont* BoldFont() { return g_celBold157 ? g_celBold157 : RegFont(); }
static ImVec2 P(float x, float y) { return ImVec2(g_org.x + x * g_s, g_org.y + y * g_s); }

static ImVec2 TW(const char* t, float size, ImFont* f = nullptr)
{
    ImFont* fnt = f ? f : RegFont();
    if (!fnt || !t) return ImVec2(0, 0);
    ImVec2 r = fnt->CalcTextSizeA(size * g_s, FLT_MAX, 0.0f, t);
    return ImVec2(r.x / g_s, r.y / g_s);
}
static void T(float x, float y, ImU32 c, const char* t, float size, ImFont* f = nullptr)
{
    ImFont* fnt = f ? f : RegFont();
    if (!fnt || !t) return;
    ImGui::GetWindowDrawList()->AddText(fnt, size * g_s, P(x, y), F(c), t);
}
static void TCR(float x, float y, ImU32 c, const char* t, float size, ImFont* f = nullptr)
{
    // text in absolute screen coords (inside child windows)
    ImFont* fnt = f ? f : RegFont();
    if (!fnt || !t) return;
    ImGui::GetWindowDrawList()->AddText(fnt, size * g_s, ImVec2(x, y), c, t);
}

static void PushPageStyle()
{
    float S = g_s;
    ImGui::PushStyleColor(ImGuiCol_Text, ImGui::ColorConvertU32ToFloat4(CEL_C_TEXTBR));
    ImGui::PushStyleColor(ImGuiCol_TextDisabled, ImGui::ColorConvertU32ToFloat4(CEL_C_TEXTDIM));
    ImGui::PushStyleColor(ImGuiCol_FrameBg, ImGui::ColorConvertU32ToFloat4(IM_COL32(31, 31, 31, 255)));
    ImGui::PushStyleColor(ImGuiCol_FrameBgHovered, ImGui::ColorConvertU32ToFloat4(IM_COL32(38, 38, 38, 255)));
    ImGui::PushStyleColor(ImGuiCol_FrameBgActive, ImGui::ColorConvertU32ToFloat4(IM_COL32(44, 44, 44, 255)));
    ImGui::PushStyleColor(ImGuiCol_Button, ImGui::ColorConvertU32ToFloat4(IM_COL32(42, 42, 48, 255)));
    ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImGui::ColorConvertU32ToFloat4(IM_COL32(52, 52, 60, 255)));
    ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImGui::ColorConvertU32ToFloat4(IM_COL32(34, 34, 40, 255)));
    ImGui::PushStyleColor(ImGuiCol_Header, ImGui::ColorConvertU32ToFloat4(CelAcc157(70)));
    ImGui::PushStyleColor(ImGuiCol_HeaderHovered, ImGui::ColorConvertU32ToFloat4(CelAcc157(100)));
    ImGui::PushStyleColor(ImGuiCol_HeaderActive, ImGui::ColorConvertU32ToFloat4(CelAcc157(130)));
    ImGui::PushStyleColor(ImGuiCol_PopupBg, ImGui::ColorConvertU32ToFloat4(IM_COL32(31, 31, 31, 250)));
    ImGui::PushStyleColor(ImGuiCol_Border, ImGui::ColorConvertU32ToFloat4(IM_COL32(42, 42, 42, 255)));
    ImGui::PushStyleColor(ImGuiCol_CheckMark, ImGui::ColorConvertU32ToFloat4(CelAcc157()));
    ImGui::PushStyleColor(ImGuiCol_SliderGrab, ImGui::ColorConvertU32ToFloat4(CelAcc157()));
    ImGui::PushStyleColor(ImGuiCol_SliderGrabActive, ImGui::ColorConvertU32ToFloat4(CelAcc157()));
    ImGui::PushStyleColor(ImGuiCol_Separator, ImGui::ColorConvertU32ToFloat4(IM_COL32(55, 55, 62, 255)));
    ImGui::PushStyleVar(ImGuiStyleVar_FrameRounding, 3.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_GrabRounding, 3.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_PopupRounding, 5.0f * S);
    ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(8.0f * S, 6.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(8.0f * S, 6.0f * S));
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(10.0f * S, 8.0f * S));
}
static void PopPageStyle()
{
    ImGui::PopStyleVar(6);
    ImGui::PopStyleColor(17);
}

static void DrawSidebar()
{
    ImDrawList* dl = ImGui::GetWindowDrawList();
    dl->AddRectFilled(P(0, 0), P(SB, H), F(C_SideBg), 20.0f * g_s,
                      ImDrawFlags_RoundCornersTopLeft | ImDrawFlags_RoundCornersBottomLeft);
    dl->AddRectFilled(P(SB, 0), P(W, H), F(C_MenuBg), 20.0f * g_s,
                      ImDrawFlags_RoundCornersTopRight | ImDrawFlags_RoundCornersBottomRight);
    dl->AddRectFilled(P(SB, 0), P(SB + 1.0f, H), F(C_SideStrip), 0.0f);

    const float titleSize = 27.0f;
    ImVec2 ts = TW("octohook", titleSize, BoldFont());
    T((SB - ts.x) * 0.5f, 40.0f - ts.y * 0.5f, CelAcc157(), "octohook", titleSize, BoldFont());

    const float rowH = 28.0f, rowGap = 6.0f;
    float ty = 68.0f;
    bool popupOpen = ImGui::IsPopupOpen(nullptr, ImGuiPopupFlags_AnyPopupId | ImGuiPopupFlags_AnyPopupLevel);
    for (int i = 0; i < k_tabN; i++)
    {
        ImGui::SetCursorScreenPos(P(10.0f, ty));
        ImGui::PushID(1000 + i);
        ImGui::InvisibleButton("##tab159", ImVec2((SB - 22.0f) * g_s, rowH * g_s));
        bool hov = ImGui::IsItemHovered();
        bool clicked = ImGui::IsItemClicked(0) && !popupOpen;
        ImGui::PopID();
        if (clicked && g_tab != i) { g_tab = i; g_tabFade = 0.0f; g_scr = 0.0f; g_scrVel = 0.0f; g_scrReset = true; }
        bool active = (g_tab == i);
        if (active || hov)
            dl->AddRectFilled(P(10.0f, ty), P(SB - 12.0f, ty + rowH), F(active ? C_RowAct : C_RowHov), 5.0f * g_s);
        float isz = 14.0f;
        ImVec2 its = TW(k_tabDefs[i].icon, isz);
        T(19.0f, ty + (rowH - its.y) * 0.5f, active ? CelAcc157() : IM_COL32(60, 38, 60, 255), k_tabDefs[i].icon, isz);
        T(19.0f + its.x + 6.0f, ty + (rowH - 15.0f) * 0.5f, active ? CEL_C_TEXTBR : CEL_C_TEXTDIM, k_tabDefs[i].name, 15.0f);
        ty += rowH + rowGap;
    }

    const char* plan = g_prem141 ? "premium" : "free";
    T(14.0f, H - 46.0f, CEL_C_TEXTDIM, "key", 13.0f);
    T(14.0f, H - 29.0f, CelAcc157(), plan, 15.0f, BoldFont());
    ImGui::SetCursorScreenPos(P(SB - 62.0f, H - 40.0f));
    ImGui::PushID("hide159");
    ImGui::InvisibleButton("##x159", ImVec2(46.0f * g_s, 24.0f * g_s));
    bool hideClicked = ImGui::IsItemClicked(0) && !popupOpen;
    bool hideHov = ImGui::IsItemHovered();
    ImGui::PopID();
    ImVec2 xs = TW(CEL_XMARK, 13.0f);
    dl->AddRectFilled(P(SB - 62.0f, H - 40.0f), P(SB - 16.0f, H - 16.0f),
                      F(hideHov ? IM_COL32(36, 36, 36, 255) : IM_COL32(26, 26, 26, 255)), 5.0f * g_s);
    T(SB - 62.0f + (46.0f - xs.x) * 0.5f, H - 40.0f + (24.0f - xs.y) * 0.5f, CEL_C_TEXT, CEL_XMARK, 13.0f);
    if (hideClicked) g_open = false;
}

static void DrawScrollbar()
{
    if (g_maxScr <= 1.0f) return;
    ImDrawList* dl = ImGui::GetWindowDrawList();
    float viewH = H - 16.0f;
    float x = W - 9.0f;
    dl->AddRectFilled(P(x, 8.0f), P(x + 3.0f, H - 8.0f), F(IM_COL32(40, 40, 46, 255)), 2.0f * g_s);
    float total = viewH + g_maxScr;
    float grabH = celmax159(viewH * (viewH / total), 30.0f);
    float t = celclamp159(g_scr / g_maxScr, 0.0f, 1.0f);
    float gy = 8.0f + (viewH - grabH) * t;
    dl->AddRectFilled(P(x, gy), P(x + 3.0f, gy + grabH), F(IM_COL32(52, 52, 58, 255)), 2.0f * g_s);
}

static void ContentBlock()
{
    ImGui::SetCursorScreenPos(P(SB, 0));
    ImGui::PushStyleColor(ImGuiCol_ChildBg, ImVec4(0, 0, 0, 0));
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(PAD * g_s, 12.0f * g_s));
    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(8.0f * g_s, 6.0f * g_s));
    ImGui::PushStyleVar(ImGuiStyleVar_ScrollbarSize, 0.0f);
    ImGui::BeginChild("##celcontent159", ImVec2((W - SB) * g_s, H * g_s), ImGuiChildFlags_None,
                      ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoScrollWithMouse);
    if (g_scrReset) { g_scr = 0.0f; g_scrVel = 0.0f; g_scrReset = false; }
    g_scr = celclamp159(g_scr, 0.0f, celmax159(g_maxScr, 0.0f));
    ImGui::SetScrollY(g_scr * g_s);
    float keep = g_alpha;
    g_alpha = keep * g_tabFade;
    PushPageStyle();
    switch (g_tab)
    {
        case 0: MenuWeapon(); break;
        case 1: MenuGame(); break;
        case 2: MenuPlayer(); break;
        case 3: MenuEnemy(); break;
        case 4: MenuEsp(); break;
        case 5: MenuTank(); break;
        case 6: MenuPremium141(); break;
        default: MenuSettings(); break;
    }
    PopPageStyle();
    g_alpha = keep;
    g_maxScr = ImGui::GetScrollMaxY() / g_s;
    ImGui::EndChild();
    ImGui::PopStyleVar(3);
    ImGui::PopStyleColor();
}

static void TouchApply()
{
    ImGuiIO& io = ImGui::GetIO();
    if (g_dragWin)
    {
        g_pos.x += io.MouseDelta.x;
        g_pos.y += io.MouseDelta.y;
    }
    if (g_touch && fabsf(io.MouseDelta.y) > 0.0f)
    {
        g_scr -= io.MouseDelta.y / g_s;
    }
}

static void TouchUpdate()
{
    ImGuiIO& io = ImGui::GetIO();
    ImVec2 m = io.MousePos;
    bool inWin = (m.x >= P(0, 0).x && m.x <= P(W, 0).x && m.y >= P(0, 0).y && m.y <= P(0, H).y);
    bool inContent = inWin && (m.x >= P(SB, 0).x);

    if (!ImGui::IsMouseDown(0))
    {
        if (g_touch)
        {
            g_touch = false;
            if (fabsf(g_tdx) > 55.0f * g_s && fabsf(g_tdx) > fabsf(g_tdy) * 1.4f)
            {
                int nt = g_tab + (g_tdx < 0.0f ? 1 : -1);
                nt = celclamp159(nt, 0, k_tabN - 1);
                if (nt != g_tab) { g_tab = nt; g_tabFade = 0.0f; g_scr = 0.0f; g_scrReset = true; }
                g_scrVel = 0.0f;
            }
            else if (fabsf(g_tdy) > 6.0f * g_s)
                g_scrVel = celclamp159((-g_tdy / g_s) * 0.35f, -60.0f, 60.0f);
        }
        g_dragWin = false;
    }

    if (ImGui::IsMouseClicked(0) && !ImGui::IsAnyItemHovered())
    {
        if (inContent) { g_touch = true; g_tdx = 0.0f; g_tdy = 0.0f; g_scrVel = 0.0f; }
        else if (inWin) { g_dragWin = true; }
    }
    if (g_touch)
    {
        g_tdx += io.MouseDelta.x;
        g_tdy += io.MouseDelta.y;
    }
    if (!g_touch && fabsf(g_scrVel) > 0.2f)
    {
        g_scr += g_scrVel;
        g_scrVel *= 0.92f;
    }
    else if (!g_touch)
        g_scrVel = 0.0f;

    g_scr = celclamp159(g_scr, 0.0f, celmax159(g_maxScr, 0.0f));
}

static void CelCollapsedButton()
{
    ImGuiIO& io = ImGui::GetIO();
    float D = celclamp159(io.DisplaySize.y / 620.0f, 1.0f, 1.7f);
    ImVec2 sz(112.0f * D, 30.0f * D);
    ImGui::SetNextWindowPos(ImVec2((io.DisplaySize.x - sz.x) * 0.5f, 10.0f));
    ImGui::SetNextWindowSize(sz);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(0, 0));
    ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0, 0, 0, 0));
    ImGui::Begin("##celcollapsed159", nullptr, ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoBackground |
                 ImGuiWindowFlags_NoSavedSettings | ImGuiWindowFlags_NoMove | ImGuiWindowFlags_NoScrollbar);
    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImVec2 p = ImGui::GetWindowPos();
    ImGui::SetCursorScreenPos(p);
    ImGui::InvisibleButton("##open159", sz);
    bool hov = ImGui::IsItemHovered();
    if (ImGui::IsItemClicked(0)) { g_open = true; g_openAnim = 0.0f; }
    dl->AddRectFilled(p, ImVec2(p.x + sz.x, p.y + sz.y), IM_COL32(20, 20, 24, hov ? 240 : 205), 10.0f * D);
    dl->AddRect(p, ImVec2(p.x + sz.x, p.y + sz.y), IM_COL32(60, 60, 68, 160), 10.0f * D, 0, 1.0f);
    const char* nm = "octohook";
    ImFont* f = BoldFont();
    float fs = 16.0f * D;
    ImVec2 ts = f ? f->CalcTextSizeA(fs, FLT_MAX, 0.0f, nm) : ImVec2(0, 0);
    dl->AddText(f, fs, ImVec2(p.x + (sz.x - ts.x) * 0.5f, p.y + (sz.y - ts.y) * 0.5f), CelAcc157(), nm);
    ImGui::End();
    ImGui::PopStyleColor();
    ImGui::PopStyleVar();
}

static void DrawMenu()
{
    ImGuiIO& io = ImGui::GetIO();
    // [cam162] no key gate: the menu opens as free, premium unlocks from its tab
    float s = celmin159((io.DisplaySize.x * 0.88f) / W, (io.DisplaySize.y * 0.94f) / H);
    s *= g_scaleMul157;
    g_s = celclamp159(s, 0.60f, 3.0f);
    g_celScale157 = g_s;

    g_openAnim += ((g_open ? 1.0f : 0.0f) - g_openAnim) * celmin159(1.0f, io.DeltaTime * 12.0f);
    g_tabFade += (1.0f - g_tabFade) * celmin159(1.0f, io.DeltaTime * 10.0f);

    if (g_pos.x < 0.0f || g_pos.y < 0.0f)
    {
        g_pos.x = (io.DisplaySize.x - W * g_s) * 0.5f;
        g_pos.y = (io.DisplaySize.y - H * g_s) * 0.5f;
    }
    TouchApply();
    g_pos.x = celclamp159(g_pos.x, -W * g_s * 0.30f, celmax159(0.0f, io.DisplaySize.x - W * g_s * 0.70f));
    g_pos.y = celclamp159(g_pos.y, 0.0f, celmax159(0.0f, io.DisplaySize.y - H * g_s * 0.40f));
    g_org = g_pos;

    if (!g_open && g_openAnim < 0.02f)
    {
        g_alpha = 1.0f;
        CelCollapsedButton();
        return;
    }
    g_alpha = g_openAnim;

    {
        ImDrawList* bg = ImGui::GetBackgroundDrawList();
        const int layers = 12;
        const float spread = 28.0f * g_s;
        for (int i = layers; i >= 1; i--)
        {
            float t = (float)i / (float)layers;
            float e = spread * t;
            float a = g_openAnim * 0.18f * (1.0f - t) * (1.0f - t);
            bg->AddRectFilled(ImVec2(g_org.x - e, g_org.y - e),
                              ImVec2(g_org.x + W * g_s + e, g_org.y + H * g_s + e),
                              IM_COL32(0, 0, 0, (int)(a * 255.0f)), (20.0f * g_s) + e * 0.6f);
        }
    }

    ImGui::SetNextWindowPos(g_org);
    ImGui::SetNextWindowSize(ImVec2(W * g_s, H * g_s));
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(0, 0));
    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(0, 0));
    ImGui::PushStyleVar(ImGuiStyleVar_WindowRounding, 0.0f);
    ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0, 0, 0, 0));
    ImGuiWindowFlags wf = ImGuiWindowFlags_NoTitleBar | ImGuiWindowFlags_NoResize |
                          ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoScrollWithMouse |
                          ImGuiWindowFlags_NoBackground | ImGuiWindowFlags_NoCollapse |
                          ImGuiWindowFlags_NoBringToFrontOnFocus | ImGuiWindowFlags_NoMove |
                          ImGuiWindowFlags_NoSavedSettings;
    ImGui::Begin("##celerity159", nullptr, wf);
    if (g_celFont157) ImGui::PushFont(g_celFont157, 15.0f * g_s);

    DrawSidebar();
    ContentBlock();
    DrawScrollbar();

    {
        float dotY = H - 12.0f;
        float totalW = (float)k_tabN * 10.0f - 4.0f;
        float dx = (W - SB - totalW) * 0.5f + SB;
        for (int i = 0; i < k_tabN; i++)
        {
            ImU32 c = (i == g_tab) ? CelAcc157() : IM_COL32(60, 60, 66, 255);
            ImGui::GetWindowDrawList()->AddCircleFilled(P(dx + (float)i * 10.0f, dotY), 2.0f * g_s, F(c), 12);
        }
    }

    TouchUpdate();

    if (g_celFont157) ImGui::PopFont();
    ImGui::End();
    ImGui::PopStyleColor();
    ImGui::PopStyleVar(3);
    g_alpha = 1.0f;
}

} // namespace cel157


// [cam163] local-only "tung tung sahur": a low-poly figure built from boxes and
// drawn with the game camera projection (nothing to load, spins above your head).
struct TungBox163 { float cx, cy, cz, hx, hy, hz; ImU32 col; };
struct TungFace163 { ImVec2 p[4]; float depth; ImU32 col; };

static void _Tung163Destroy164()
{
    if (!s_tungGo164) return;
    for (int i = 0; i < s_tungHideN164; i++)
    {
        if (s_tungHide164[i])
        {
            if (g_mCompSetEn164 && g_mCompSetEn164->methodPointer)
            {
                bool en = true;
                ((void (*)(uintptr_t, bool))(g_mCompSetEn164->methodPointer))((uintptr_t)s_tungHide164[i], en);
            }
            s_tungHide164[i] = NULL;
        }
    }
    if (s_domain && Object_Destroy)
    {
        Il2CppException* ex = NULL;
        API::il2cpp_runtime_invoke(Object_Destroy, s_tungGo164, NULL, &ex);
    }
    s_tungGo164 = NULL;
    s_tungMesh164 = NULL;
    s_tungMat164 = NULL;
    s_tungHideN164 = 0;
    s_tungBuilt164 = false;
}

// [cam164] build the Tung Tung Sahur mesh/material once
static bool _Tung163FillMesh()
{
    if (!g_MeshKlass164 || !g_mMeshCtor164 || !g_mMeshSetVerts164 || !g_mMeshSetUv164 || !g_mMeshSetTris164 || !g_mMeshRenorm164)
        return false;
    s_tungMesh164 = API::il2cpp_object_new(g_MeshKlass164);
    if (!s_tungMesh164) return false;

    void* a1[1];
    a1[0] = API::il2cpp_array_new(g_Vector2Klass164, TUNG_VERT_COUNT);
    Vector2* uvs = (Vector2*)il2cpp_array_addr_with_size(a1[0], 0, sizeof(Vector2));
    for (int i = 0; i < TUNG_VERT_COUNT; i++)
        uvs[i] = Vector2{ g_tungUvs[i * 2], g_tungUvs[i * 2 + 1] };
    ((void (*)(uintptr_t, void*))(g_mMeshSetUv164->methodPointer))((uintptr_t)s_tungMesh164, a1[0]);

    void* a2[1];
    a2[0] = API::il2cpp_array_new(g_Vector3Klass, TUNG_VERT_COUNT);
    Vector3* verts = (Vector3*)il2cpp_array_addr_with_size(a2[0], 0, sizeof(Vector3));
    for (int i = 0; i < TUNG_VERT_COUNT; i++)
        verts[i] = Vector3{ g_tungVerts[i * 3], g_tungVerts[i * 3 + 1], g_tungVerts[i * 3 + 2] };
    ((void (*)(uintptr_t, void*))(g_mMeshSetVerts164->methodPointer))((uintptr_t)s_tungMesh164, a2[0]);

    void* a3[1];
    a3[0] = API::il2cpp_array_new(g_Int32Klass, TUNG_TRI_COUNT * 3);
    int* tris = (int*)il2cpp_array_addr_with_size(a3[0], 0, sizeof(int));
    for (int i = 0; i < TUNG_TRI_COUNT * 3; i++)
        tris[i] = g_tungTris[i];
    ((void (*)(uintptr_t, void*))(g_mMeshSetTris164->methodPointer))((uintptr_t)s_tungMesh164, a3[0]);

    ((void (*)(uintptr_t))(g_mMeshRenorm164->methodPointer))((uintptr_t)s_tungMesh164);
    return true;
}

static bool _Tung163FillTex()
{
    if (!g_TexKlass164 || !g_mTexCtor164 || !g_mTexSetPix164 || !g_mTexApply164)
        return false;
    s_tungTex164 = API::il2cpp_object_new(g_TexKlass164);
    if (!s_tungTex164) return false;
    Il2CppException* ex = NULL;
    int tw164 = TUNG_TEX_W, th164 = TUNG_TEX_H;
    void* tc[2] = { &tw164, &th164 };
    API::il2cpp_runtime_invoke(g_mTexCtor164, s_tungTex164, tc, &ex);

    void* pa[1];
    pa[0] = API::il2cpp_array_new(g_Color32Klass164, TUNG_TEX_W * TUNG_TEX_H);
    uint8_t* pix = (uint8_t*)il2cpp_array_addr_with_size(pa[0], 0, 4u);
    for (int i = 0; i < TUNG_TEX_W * TUNG_TEX_H; i++)
    {
        pix[i * 4 + 0] = g_tungTex[i * 4 + 0];
        pix[i * 4 + 1] = g_tungTex[i * 4 + 1];
        pix[i * 4 + 2] = g_tungTex[i * 4 + 2];
        pix[i * 4 + 3] = g_tungTex[i * 4 + 3];
    }
    ((void (*)(uintptr_t, void*))(g_mTexSetPix164->methodPointer))((uintptr_t)s_tungTex164, pa[0]);
    ((void (*)(uintptr_t))(g_mTexApply164->methodPointer))((uintptr_t)s_tungTex164);

    return true;
}

static bool _Tung163FillMat()
{
    if (!g_MaterialKlass65 || !g_mMatCreate164 || !g_mMatSetMainTex164)
        return false;
    s_tungMat164 = API::il2cpp_object_new(g_MaterialKlass65);
    if (!s_tungMat164) return false;
    void* ca[1] = { API::il2cpp_string_new("Standard") };
    ((void (*)(uintptr_t, Il2CppObject*))(g_mMatCreate164->methodPointer))((uintptr_t)s_tungMat164, (Il2CppObject*)ca[0]);
    void* ma[1] = { s_tungTex164 };
    ((void (*)(uintptr_t, Il2CppObject*))(g_mMatSetMainTex164->methodPointer))((uintptr_t)s_tungMat164, (Il2CppObject*)ma[0]);
    return true;
}

// [cam164] bind the model to the head bone; face the camera; sit above the head
static void _Tung163Build(Il2CppObject* go, Il2CppObject* headTf)
{
    if (!go || !headTf) return;
    if (!s_tungMesh164 && !_Tung163FillMesh()) return;
    if (!s_tungTex164 && !_Tung163FillTex()) return;
    if (!s_tungMat164 && !_Tung163FillMat()) return;

    Il2CppObject* goTf = (Il2CppObject*)invoke<Il2CppObject*>(Component_get_transform, go);
    if (!goTf) return;

    // parent to head bone
    if (g_mTfSetParent164 && g_mTfSetParent164->methodPointer)
        ((void (*)(uintptr_t, Il2CppObject*))(g_mTfSetParent164->methodPointer))((uintptr_t)goTf, headTf);

    // face the camera
    uintptr_t camera = (libaddress) ? ((uintptr_t(*)(void))(libaddress + RVA_Camera_get_main))() : 0;
    if (camera && Transform_get_position && Transform_get_position->methodPointer)
    {
        Vector3 cp = ((Vector3 (*)(uintptr_t))(Transform_get_position->methodPointer))(camera);
        Vector3 hp = ((Vector3 (*)(uintptr_t))(Transform_get_position->methodPointer))((uintptr_t)headTf);
        Vector3 dir = { hp.X - cp.X, hp.Y - cp.Y, hp.Z - cp.Z };
        float len = (float)sqrt(dir.X * dir.X + dir.Y * dir.Y + dir.Z * dir.Z);
        if (len > 0.001f)
            s_tungYaw164 = atan2f(-dir.Z, dir.X);
    }

    float sz = Menu.Player.fTungSize163;
    Vector3 sc = { sz, sz, sz };
    Vector3 rot = { 0.0f, s_tungYaw164, 0.0f };
    Vector3 pos = { 0.0f, 1.75f * sz, 0.0f };
    if (g_mTpSetLocalPos79 && g_mTpSetLocalPos79->methodPointer)
        ((void (*)(uintptr_t, Vector3))(g_mTpSetLocalPos79->methodPointer))((uintptr_t)goTf, pos);
    if (g_mTfSetEuler164 && g_mTfSetEuler164->methodPointer)
        ((void (*)(uintptr_t, Vector3))(g_mTfSetEuler164->methodPointer))((uintptr_t)goTf, rot);
    if (g_mTpSetLocalScale79 && g_mTpSetLocalScale79->methodPointer)
        ((void (*)(uintptr_t, Vector3))(g_mTpSetLocalScale79->methodPointer))((uintptr_t)goTf, sc);

    if (g_mCompSetEn164 && g_mCompSetEn164->methodPointer)
        ((void (*)(uintptr_t, bool))(g_mCompSetEn164->methodPointer))((uintptr_t)goTf, true);
}

static void _Tung163Draw()
{
    if (!Menu.Player.bTung163)
    {
        if (s_tungBuilt164)
            _Tung163Destroy164();
        return;
    }
    Il2CppObject* pl = (Il2CppObject*)(uintptr_t)s_PlayerNetworkLocalPlayer;
    if (!pl) return;

    Il2CppObject* rootTf = (Il2CppObject*)invoke<Il2CppObject*>(Component_get_transform, pl);
    if (!rootTf) return;
    uintptr_t animator = *(uintptr_t*)((uintptr_t)pl + OFF_BlPlayerSetup_Animator);
    Il2CppObject* bt = (Il2CppObject*)((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(animator, 10);
    if (!bt)
    {
        Vector3 feet = ((Vector3 (*)(uintptr_t))(Transform_get_position->methodPointer))((uintptr_t)rootTf);
        bt = API::il2cpp_object_new(g_TransformKlass164);
        Vector3 hd = { feet.X, feet.Y + 1.72f, feet.Z };
        if (g_mTpSetLocalPos79 && g_mTpSetLocalPos79->methodPointer)
            ((void (*)(uintptr_t, Vector3))(g_mTpSetLocalPos79->methodPointer))((uintptr_t)bt, hd);
    }

    if (!s_tungBuilt164)
    {
        // fill mesh/tex/mat BEFORE the GameObject is wired up
        if ((!s_tungMesh164 && !_Tung163FillMesh()) ||
            (!s_tungTex164 && !_Tung163FillTex()) ||
            (!s_tungMat164 && !_Tung163FillMat()))
            return;
        if (!s_tungGo164)
        {
            if (!g_mCreatePrimitive79 || !g_mGoAddComp79)
                return;
            int pt164 = 3; // Cube
            s_tungGo164 = (Il2CppObject*)invoke<Il2CppObject*>(g_mCreatePrimitive79, NULL, &pt164);
            if (!s_tungGo164) return;
            Il2CppObject* tfType164 = API::il2cpp_type_get_object(&g_MeshFilterKlass164->byval_arg);
            Il2CppObject* rfType164 = API::il2cpp_type_get_object(&g_MeshRendererKlass164->byval_arg);
            if (tfType164)
                ((void (*)(uintptr_t, Il2CppObject*))(g_mGoAddComp79->methodPointer))((uintptr_t)s_tungGo164, tfType164);
            Il2CppObject* mf = (Il2CppObject*)invoke<Il2CppObject*>(g_mGoGetCompStr164, s_tungGo164, (void*)API::il2cpp_string_new("MeshFilter"));
            if (mf && g_mMFSetShared164)
            {
                void* ma[1] = { s_tungMesh164 };
                ((void (*)(uintptr_t, Il2CppObject*))(g_mMFSetShared164->methodPointer))((uintptr_t)mf, (Il2CppObject*)ma[0]);
            }
            if (rfType164)
                ((void (*)(uintptr_t, Il2CppObject*))(g_mGoAddComp79->methodPointer))((uintptr_t)s_tungGo164, rfType164);
            Il2CppObject* mr = (Il2CppObject*)invoke<Il2CppObject*>(g_mGoGetCompStr164, s_tungGo164, (void*)API::il2cpp_string_new("MeshRenderer"));
            if (mr && g_mRendSetMat164 && s_tungMat164)
            {
                void* ma2[1] = { s_tungMat164 };
                ((void (*)(uintptr_t, Il2CppObject*))(g_mRendSetMat164->methodPointer))((uintptr_t)mr, (Il2CppObject*)ma2[0]);
            }
        }
        // hide player renderers once (optional toggle)
        if (s_tungHideN164 == 0 && g_mGetCompsInChildren && g_mGetCompsInChildren->methodPointer && g_ComponentKlass164)
        {
            Il2CppObject* compType164 = API::il2cpp_type_get_object(&g_ComponentKlass164->byval_arg);
            Il2CppArraySize* arr = (Il2CppArraySize*)invoke<Il2CppObject*>(g_mGetCompsInChildren, pl, (void**)&compType164);
            if (arr)
            {
                int n = (int)arr->max_length;
                for (int i = 0; i < n && s_tungHideN164 < 8; i++)
                    s_tungHide164[s_tungHideN164++] = (Il2CppObject*)il2cpp_array_addr_with_size(arr, i, sizeof(Il2CppObject*));
            }
        }
        for (int i = 0; i < s_tungHideN164; i++)
        {
            if (s_tungHide164[i] && !Menu.Player.bTungHide163 && g_mCompSetEn164 && g_mCompSetEn164->methodPointer)
                ((void (*)(uintptr_t, bool))(g_mCompSetEn164->methodPointer))((uintptr_t)s_tungHide164[i], false);
        }
        _Tung163Build(s_tungGo164, bt);
        s_tungBuilt164 = true;
    }
    else if (g_mTpSetLocalScale79 && g_mTpSetLocalScale79->methodPointer && s_tungGo164)
    {
        Il2CppObject* goTf = (Il2CppObject*)invoke<Il2CppObject*>(Component_get_transform, s_tungGo164);
        if (goTf)
        {
            float sz = Menu.Player.fTungSize163;
            Vector3 sc = { sz, sz, sz };
            ((void (*)(uintptr_t, Vector3))(g_mTpSetLocalScale79->methodPointer))((uintptr_t)goTf, sc);
        }
    }
}

// pill watermark in the celerity style (segments, dividers, 10u radius, draggable)
static void CelWatermark157()
{
    ImGuiIO& io = ImGui::GetIO();
    if (!g_celWmOn157) return;
    if (io.DisplaySize.x < 100.0f || io.DisplaySize.y < 100.0f) return;

    const float D = celclamp159(io.DisplaySize.y / 620.0f, 1.0f, 1.75f);

    static int    s_fps = 0;
    static int    s_frames = 0;
    static double s_t0 = 0.0;
    s_frames++;
    double now = ImGui::GetTime();
    if (s_t0 <= 0.0) s_t0 = now;
    if (now - s_t0 >= 0.5)
    {
        s_fps = (int)(s_frames / (now - s_t0) + 0.5);
        s_frames = 0;
        s_t0 = now;
    }
    char fb[24]; snprintf(fb, sizeof(fb), "%d fps", s_fps);
    char pb[24]; snprintf(pb, sizeof(pb), "%d", (int)s_PlayersList.size() + 1);
    char tb[24] = "--:--";
    {
        std::time_t t = std::time(nullptr);
        std::tm lt {};
        localtime_r(&t, &lt);
        std::strftime(tb, sizeof(tb), "%H:%M", &lt);
    }

    struct Seg { const char* ic; const char* tx; bool bold; };
    Seg segs[4];
    int n = 0;
    segs[n++] = Seg{ nullptr, "octohook", true };
    if (g_celWmElems157 & 1) segs[n++] = Seg{ CEL_CHART, fb, false };
    if (g_celWmElems157 & 2) segs[n++] = Seg{ CEL_USERS, pb, false };
    if (g_celWmElems157 & 4) segs[n++] = Seg{ CEL_CLOCK, tb, false };

    ImFont* bf = g_celBold157 ? g_celBold157 : ImGui::GetFont();
    ImFont* rf = g_celFont157 ? g_celFont157 : ImGui::GetFont();
    if (!bf || !rf) return;

    const float fsb = 17.0f * D, fsr = 15.0f * D;
    const float pill_h = 28.0f * D, padx = 11.0f * D, gap = 5.0f * D, corner = 10.0f * D;

    float w[4] = { 0, 0, 0, 0 };
    float total = 0.0f;
    for (int i = 0; i < n; i++)
    {
        ImFont* f = segs[i].bold ? bf : rf;
        float fs = segs[i].bold ? fsb : fsr;
        float tw = f->CalcTextSizeA(fs, FLT_MAX, 0.0f, segs[i].tx).x;
        float iw = segs[i].ic ? rf->CalcTextSizeA(fsr, FLT_MAX, 0.0f, segs[i].ic).x + gap : 0.0f;
        w[i] = padx * 2.0f + iw + tw;
        total += w[i];
    }
    if (total < 100.0f) total = 100.0f;

    if (cel157::g_wmX < 0.0f || cel157::g_wmY < 0.0f)
    {
        cel157::g_wmX = io.DisplaySize.x - total - 18.0f;
        cel157::g_wmY = 18.0f;
    }
    cel157::g_wmX = celclamp159(cel157::g_wmX, 0.0f, celmax159(0.0f, io.DisplaySize.x - total));
    cel157::g_wmY = celclamp159(cel157::g_wmY, 0.0f, celmax159(0.0f, io.DisplaySize.y - pill_h));

    ImVec2 mp = io.MousePos;
    bool inside = mp.x >= cel157::g_wmX && mp.x <= cel157::g_wmX + total &&
                  mp.y >= cel157::g_wmY && mp.y <= cel157::g_wmY + pill_h;
    if (ImGui::IsMouseClicked(0) && inside) cel157::g_wmDrag = true;
    if (!ImGui::IsMouseDown(0)) cel157::g_wmDrag = false;
    if (cel157::g_wmDrag)
    {
        cel157::g_wmX += io.MouseDelta.x;
        cel157::g_wmY += io.MouseDelta.y;
        cel157::g_wmX = celclamp159(cel157::g_wmX, 0.0f, celmax159(0.0f, io.DisplaySize.x - total));
        cel157::g_wmY = celclamp159(cel157::g_wmY, 0.0f, celmax159(0.0f, io.DisplaySize.y - pill_h));
    }

    ImDrawList* dl = ImGui::GetForegroundDrawList();
    const float px = cel157::g_wmX, py = cel157::g_wmY;
    dl->AddRectFilled(ImVec2(px, py), ImVec2(px + total, py + pill_h), IM_COL32(20, 20, 24, 180), corner);
    dl->AddRect(ImVec2(px, py), ImVec2(px + total, py + pill_h), IM_COL32(60, 60, 68, 120), corner, 0, 1.0f);

    float divx = px;
    for (int i = 0; i < n; i++)
    {
        divx += w[i];
        if (i < n - 1)
            dl->AddLine(ImVec2(divx, py + 5.0f * D), ImVec2(divx, py + pill_h - 5.0f * D),
                        IM_COL32(60, 60, 68, 160), 1.0f);
    }

    const ImU32 iconCol = CelAcc157(230);
    const ImU32 nameCol = IM_COL32(245, 245, 245, 255);
    const ImU32 valCol  = IM_COL32(200, 200, 205, 230);
    float cx = px;
    for (int i = 0; i < n; i++)
    {
        ImFont* f = segs[i].bold ? bf : rf;
        float fs = segs[i].bold ? fsb : fsr;
        float iw = segs[i].ic ? rf->CalcTextSizeA(fsr, FLT_MAX, 0.0f, segs[i].ic).x + gap : 0.0f;
        float tw = f->CalcTextSizeA(fs, FLT_MAX, 0.0f, segs[i].tx).x;
        float x = cx + (w[i] - (iw + tw)) * 0.5f;
        if (segs[i].ic)
        {
            dl->AddText(rf, fsr, ImVec2(x, py + (pill_h - fsr) * 0.5f), iconCol, segs[i].ic);
            x += iw;
        }
        float yy = py + (pill_h - fs) * 0.5f;
        dl->AddText(f, fs, ImVec2(x + 1.0f, yy + 1.0f), IM_COL32(0, 0, 0, 140), segs[i].tx);
        dl->AddText(f, fs, ImVec2(x, yy), segs[i].bold ? nameCol : valCol, segs[i].tx);
        cx += w[i];
    }
}

static void CelMenu157()
{
    OctoMusicTick();
    cel157::DrawMenu();
}

static void OnRenderGUI()
{
    { // [repack89] Velocity design space 700x450 scaled to display
        ImGuiIO& io89 = ImGui::GetIO();
        float dsW89 = io89.DisplaySize.x > 1.0f ? io89.DisplaySize.x : 1280.0f;
        float dsH89 = io89.DisplaySize.y > 1.0f ? io89.DisplaySize.y : 720.0f;
        float s89 = dsW89 * 0.96f / 700.0f;
        float s89h = dsH89 * 0.94f / 450.0f;
        if (s89h < s89) s89 = s89h;
        if (s89 < 1.15f) s89 = 1.15f;
        if (s89 > 2.6f) s89 = 2.6f;
        g_velS89 = s89;
    }
    // if (bShowInfo)
        // return ShowInfo(&bShowInfo);

    // patched: standalone test APK (no game attached) -> placeholder window
    if (s_Standalone && s_WaitingForLoad)
    {
        ImGui::Begin("OctoHook 1.9.66");
        ImGui::Text("Standalone mode: game (libil2cpp) not detected.");
        ImGui::Text("Inject into Simple Sandbox 2 to use full menu.");
        ImGui::Separator();
        static bool testCheck = false;
        VelToggle89("Test checkbox", &testCheck);
        static float testSlider = 0.5f;
        VelSliderFloat89("Test slider", &testSlider, 0.0f, 1.0f);
        ImGui::End();
        return;
    }

    /*
    ImGuiIO& io = ImGui::GetIO();

    float deltaTime = ImGui::GetIO().DeltaTime;
    ImDrawList* Tasbih = ImGui::GetForegroundDrawList();
    float screen_w = io.DisplaySize.x;
    float screen_h = io.DisplaySize.y;

    Tasbih->AddRectFilled(ImVec2((screen_w - 280) / 2, screen_h - 35), ImVec2((screen_w + 280) / 2, screen_h - 29), IM_COL32(255, 255, 255, 60), 10.0f);

    float step = deltaTime * 5.0f; 
    if (Ummah.opened)
        Ummah.animation_progress = fminf(Ummah.animation_progress + step, 1.0f);
    else
        Ummah.animation_progress = fmaxf(Ummah.animation_progress - step, 0.0f);

    ImGui::PushStyleVar(ImGuiStyleVar_Alpha, Ummah.animation_progress);
    */

    /*
    if (Ummah.animation_progress < 0.99f && !ImGui::IsMouseDragging(0)) {
        float offset_y = (1.0f - Ummah.animation_progress) * 120.0f;
        ImGui::SetNextWindowPos(ImVec2(screen_w/2.0f, (screen_h/2.0f) + offset_y), ImGuiCond_Always, ImVec2(0.5f, 0.5f));
    }
    */

    CelMenu157(); // [cam157] celerity-style menu

    // ImGui::PopStyleVar();
}


static uintptr_t getPlayerDir(uintptr_t camera, uintptr_t localPlayer, float value)
{
    value *= 360.0f;

    uintptr_t Animator = *(uintptr_t*)(localPlayer + OFF_BlPlayerSetup_Animator);
    if (!Animator)
        return 0x0;

    uintptr_t transform = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator, 10);
    if (!transform)
        return 0x0;

    Vector3 localPosition = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(transform);

    Vector3 direction = ((Vector3(*)(uintptr_t))(libaddress + RVA_Transform_get_forward))(
                ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(camera)
            );

	uintptr_t targetPlayer = 0x0;
    for (auto& player : s_PlayersList)
    {
        if (!((bool(*)(uintptr_t))(libaddress + RVA_Object_op_Implicit))(player))
            continue;

        uintptr_t Animator = *(uintptr_t*)(player + OFF_BlPlayerSetup_Animator);
        if (!Animator)
            continue;

        uintptr_t transform = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator, 10);
        if (!transform)
            continue;

        Vector3 position = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(transform);

        Vector3 dir = Vector3::Normalized(position - localPosition);

        float angle = Vector3::Angle(dir, direction) * 360;

        float distanceToMe = Vector3::Distance(localPlayer, position);
        if (angle < value)
        {
            targetPlayer = player;
            break;
        }
	}
	return targetPlayer;
}

// [repack90] Jump Wave ESP: per-player vertical-velocity tracking; on
// landing (falling fast -> stopped) spawn an expanding ring at the feet.
struct JumpTrack90 { float lastY = 0.0f; float vy = 0.0f; double airStart = 0.0; double lastSeen = 0.0; bool airborne = false; bool falling = false; };
struct JumpWave90 { Vector3 pos; double born = 0.0; };
static std::unordered_map<uintptr_t, JumpTrack90> s_jumpTrack90;
static std::vector<JumpWave90> s_jumpWaves90;

static void OnDrawBackground(ImDrawList* draw_list)
{
    if (!s_PlayerNetworkLocalPlayer)
        return;

    uintptr_t camera = ((uintptr_t(*)(void))(libaddress + RVA_Camera_get_main))();
    if (!camera)
        return;

    auto target = getPlayerDir(camera, s_PlayerNetworkLocalPlayer, Menu.Weapon.fov);
    auto& io = ImGui::GetIO();

    if (!Menu.esp.jumpWave && !s_jumpWaves90.empty())
        s_jumpWaves90.clear(); // [repack90]

    // [repack79] local root position for distance labels
    Vector3 localPos{0.0f, 0.0f, 0.0f};
    bool hasLocalPos = false;
    if (Transform_get_position && Transform_get_position->methodPointer && Component_get_transform && Component_get_transform->methodPointer)
    {
        uintptr_t lt = ((uintptr_t (*)(uintptr_t))(Component_get_transform->methodPointer))(s_PlayerNetworkLocalPlayer);
        if (lt)
        {
            localPos = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(lt);
            hasLocalPos = true;
        }
    }

    for (auto& player : s_PlayersList)
    {
        if (!((bool(*)(uintptr_t))(libaddress + RVA_Object_op_Implicit))(player))
            continue;
        if (player == s_PlayerNetworkLocalPlayer)
            continue; // [repack87] never draw ESP on self
        if (!Transform_get_position || !Transform_get_position->methodPointer)
            continue;

        // [repack87] anchors that cannot silently die: feet from the root
        // transform (always present); head from bone 11 (Head) -> 10 (Neck)
        // -> root + 1.72m. The old code hard-required Animator + bone 11, so
        // a null bone (custom skeletons) killed the whole ESP invisibly.
        uintptr_t rootT = (Component_get_transform && Component_get_transform->methodPointer)
            ? ((uintptr_t (*)(uintptr_t))(Component_get_transform->methodPointer))(player) : 0;
        Vector3 feetPos{0.0f, 0.0f, 0.0f};
        bool haveFeet = false;
        if (rootT)
        {
            feetPos = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(rootT);
            haveFeet = true;
        }

        Vector3 headPos{0.0f, 0.0f, 0.0f};
        bool haveHead = false;
        uintptr_t Animator = *(uintptr_t*)(player + OFF_BlPlayerSetup_Animator);
        if (Animator)
        {
            const int espBones87[2] = {11, 10}; // Head, Neck
            for (int bi = 0; bi < 2 && !haveHead; bi++)
            {
                uintptr_t bt = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator, espBones87[bi]);
                if (bt)
                {
                    headPos = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(bt);
                    haveHead = true;
                }
            }
        }
        if (!haveHead && haveFeet)
        {
            headPos = feetPos;
            headPos.Y += 1.72f;
            haveHead = true;
        }
        if (!haveHead)
            continue;
        if (!haveFeet)
        {
            feetPos = headPos;
            feetPos.Y -= 1.72f;
            haveFeet = true;
        }
        if (Menu.esp.jumpWave)
        {
            double now90 = ImGui::GetTime();
            JumpTrack90& tr90 = s_jumpTrack90[player];
            float dt90 = io.DeltaTime > 0.0001f ? io.DeltaTime : 0.016f;
            tr90.vy = (tr90.lastSeen > 0.0) ? (feetPos.Y - tr90.lastY) / dt90 : 0.0f;
            if (tr90.vy > 2.5f) { tr90.airborne = true; tr90.falling = false; tr90.airStart = now90; }
            else if (tr90.airborne && tr90.vy < -2.5f) tr90.falling = true;
            if (tr90.airborne && tr90.falling && tr90.vy >= -0.8f && now90 - tr90.airStart > 0.2)
            {
                JumpWave90 wv90; wv90.pos = feetPos; wv90.born = now90;
                s_jumpWaves90.push_back(wv90);
                tr90.airborne = false;
                tr90.falling = false;
            }
            tr90.lastY = feetPos.Y;
            tr90.lastSeen = now90;
        }

        Vector3 headScr = ((Vector3(*)(uintptr_t, Vector3))(libaddress + RVA_Camera_WorldToScreenPoint))(camera, headPos);
        if (headScr.Z < 0.1f)
            continue;

        ImVec2 headPt(headScr.X, io.DisplaySize.y - headScr.Y);
        bool isTarget = (Menu.esp.target && player == target);
        ImU32 col = isTarget ? IM_COL32(255, 210, 60, 255) : IM_COL32(255, 70, 60, 255);

        if (Menu.esp.line)
            draw_list->AddLine(ImVec2(io.DisplaySize.x / 2.0f, io.DisplaySize.y), headPt, col, isTarget ? 1.4f : 1.0f);

        if (Menu.esp.box)
        {
            if (rootT)
            {
                Vector3 feetScr = ((Vector3(*)(uintptr_t, Vector3))(libaddress + RVA_Camera_WorldToScreenPoint))(camera, feetPos);
                if (feetScr.Z >= 0.1f)
                {
                    float topY = headPt.y - 6.0f;
                    float botY = io.DisplaySize.y - feetScr.Y;
                    float h = botY - topY;
                    if (h > 4.0f)
                    {
                        float w = h * 0.52f;
                        float cx = (headPt.x + feetScr.X) * 0.5f;
                        ImVec2 mn(cx - w * 0.5f, topY), mx(cx + w * 0.5f, botY);
                        // [repack79] styled box: soft dark fill, dark outline, colored rounded edge
                        draw_list->AddRectFilled(mn, mx, IM_COL32(0, 0, 0, 55), 5.0f);
                        draw_list->AddRect(mn, mx, IM_COL32(0, 0, 0, 160), 5.0f, 0, 2.6f);
                        draw_list->AddRect(mn, mx, col, 5.0f, 0, 1.4f);
                        // head dot exactly on the head bone projection
                        draw_list->AddCircle(headPt, 3.4f, IM_COL32(0, 0, 0, 180));
                        draw_list->AddCircleFilled(headPt, 2.4f, col);

                        if (Menu.esp.nameDist)
                        {
                            std::string label;
                            uintptr_t pn = *(uintptr_t*)(player + OFF_BlPlayerSetup_PlayerNetwork);
                            uintptr_t pv = pn ? *(uintptr_t*)(pn + OFF_PlayerNetwork_PhotonView) : 0;
                            uintptr_t owner = pv ? *(uintptr_t*)(pv + OFF_PhotonView_Owner) : 0;
                            Il2CppString* nick = owner ? *(Il2CppString**)(owner + 0x20) : NULL;
                            if (nick) label = to_string(nick);
                            if (label.empty()) label = "Player";
                            if (hasLocalPos)
                            {
                                float dx = feetPos.X - localPos.X, dy = feetPos.Y - localPos.Y, dz = feetPos.Z - localPos.Z;
                                char buf[48];
                                snprintf(buf, sizeof(buf), "[%dm]", (int)(sqrtf(dx * dx + dy * dy + dz * dz) + 0.5f));
                                label += " ";
                                label += buf;
                            }
                            ImVec2 ts = ImGui::CalcTextSize(label.c_str());
                            ImVec2 tp(cx - ts.x * 0.5f, topY - ts.y - 3.0f);
                            draw_list->AddText(ImVec2(tp.x + 1, tp.y + 1), IM_COL32(0, 0, 0, 200), label.c_str());
                            draw_list->AddText(tp, IM_COL32(240, 240, 245, 255), label.c_str());
                        }
                    }
                }
            }
        }
    }

    // [repack92] Jump Wave for the LOCAL player too: the ESP players list
    // holds remotes only (local is promoted out of it), so track self here.
    if (Menu.esp.jumpWave && s_PlayerNetworkLocalPlayer && Component_get_transform && Component_get_transform->methodPointer && Transform_get_position && Transform_get_position->methodPointer)
    {
        uintptr_t lt92 = ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(s_PlayerNetworkLocalPlayer);
        if (lt92)
        {
            Vector3 feet92 = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(lt92);
            double now92 = ImGui::GetTime();
            JumpTrack90& tr92 = s_jumpTrack90[s_PlayerNetworkLocalPlayer];
            float dt92 = io.DeltaTime > 0.0001f ? io.DeltaTime : 0.016f;
            tr92.vy = (tr92.lastSeen > 0.0) ? (feet92.Y - tr92.lastY) / dt92 : 0.0f;
            if (tr92.vy > 2.5f) { tr92.airborne = true; tr92.falling = false; tr92.airStart = now92; }
            else if (tr92.airborne && tr92.vy < -2.5f) tr92.falling = true;
            if (tr92.airborne && tr92.falling && tr92.vy >= -0.8f && now92 - tr92.airStart > 0.2)
            {
                JumpWave90 wv92; wv92.pos = feet92; wv92.born = now92;
                s_jumpWaves90.push_back(wv92);
                tr92.airborne = false;
                tr92.falling = false;
            }
            tr92.lastY = feet92.Y;
            tr92.lastSeen = now92;
        }
    }

    // [repack90] Jump Wave rings: expanding ground circles fading out
    if (!s_jumpWaves90.empty())
    {
        double nowW90 = ImGui::GetTime();
        const float lifeW90 = 0.9f;
        for (size_t wi90 = s_jumpWaves90.size(); wi90-- > 0;)
        {
            JumpWave90& wv90 = s_jumpWaves90[wi90];
            float age90 = (float)(nowW90 - wv90.born);
            if (age90 < 0.0f || age90 > lifeW90)
            {
                s_jumpWaves90.erase(s_jumpWaves90.begin() + (long)wi90);
                continue;
            }
            float t90 = age90 / lifeW90;
            float ease90 = 1.0f - (1.0f - t90) * (1.0f - t90);
            for (int ring90 = 0; ring90 < 2; ring90++)
            {
                float rad90 = (0.4f + ease90 * 3.1f) * (ring90 ? 0.62f : 1.0f);
                int alpha90 = (int)(255.0f * (1.0f - t90) * (ring90 ? 0.55f : 1.0f));
                const int SEG90 = 28;
                ImVec2 prevPt90(0, 0);
                bool havePrev90 = false;
                for (int si90 = 0; si90 <= SEG90; si90++)
                {
                    float ang90 = (float)si90 / (float)SEG90 * 6.2831853f;
                    Vector3 sp90{wv90.pos.X + cosf(ang90) * rad90, wv90.pos.Y + 0.05f, wv90.pos.Z + sinf(ang90) * rad90};
                    Vector3 sc90 = ((Vector3(*)(uintptr_t, Vector3))(libaddress + RVA_Camera_WorldToScreenPoint))(camera, sp90);
                    if (sc90.Z < 0.1f) { havePrev90 = false; continue; }
                    ImVec2 pt90(sc90.X, io.DisplaySize.y - sc90.Y);
                    if (havePrev90)
                        draw_list->AddLine(prevPt90, pt90, IM_COL32(240, 240, 245, alpha90), 2.5f);
                    prevPt90 = pt90;
                    havePrev90 = true;
                }
            }
        }
        // stale track cleanup
        for (auto it90 = s_jumpTrack90.begin(); it90 != s_jumpTrack90.end();)
        {
            if (nowW90 - it90->second.lastSeen > 3.0)
                it90 = s_jumpTrack90.erase(it90);
            else
                ++it90;
        }
    }
}
void (*CallAnticCheatCheck)(uintptr_t);
void _CallAnticCheatCheck(uintptr_t instance)
{
    LOGI("CallAnticCheatCheck");

    if (bInitializedLoad)
        return;
    bInitializedLoad = 1;

    auto gameObject = invoke<Il2CppObject*>(Resources_Load, NULL, API::il2cpp_string_new("PrefabLogin"));
    if (gameObject == NULL)
    {
        LOGE("[!] Fail to load gameObject");
    } else
    {
        LOGD("[+] Instantiate scene.");

        if (invoke<Il2CppObject*>(Object_Instantiate, NULL, gameObject) == NULL)
        {
            LOGE("[!] Fail to Instantiate gameObject");
        } else
        {
            LOGI("[+] Loading second scene.");

            ((uintptr_t (*)(int, int))(libaddress + RVA_SceneManager_LoadScene_int_mode))(1, 0);
        }
    }
}

static Il2CppClass* GetPlayerCombinedInfoRequestParams_class = NULL;
static Il2CppClass* LoginWithCustomIDRequest_class = NULL;

bool (*PlayerPrefs_HasKey)(Il2CppString*);

static const MethodInfo* PlayerPrefs_SetString = NULL;
static const MethodInfo* PlayerPrefs_GetString = NULL;

std::string generate_random_string(size_t length)
{
    const std::string characters =
        "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

    std::random_device rd; 
    std::mt19937 engine(rd()); 
    std::uniform_int_distribution<> dist(0, characters.size() - 1);

    std::string random_string;
    random_string.reserve(length);

    for (size_t i = 0; i < length; ++i) {
        random_string += characters[dist(engine)];
    }
    
    return random_string;
}

void (*PlayFabClientAPI_LoginWithAndroidDeviceID)(uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);
static void* g_miGetTitleId = NULL; // PlayFabSettings.get_TitleId MethodInfo (repack13 diag)
static void* g_LoginWithCustomIDFn = NULL; // PlayFabClientAPI.LoginWithCustomID methodPointer (repack15)
static void* g_miLoginWithCustomID = NULL;  // its MethodInfo*
static void* g_LoginCustomCtorFn = NULL;     // LoginWithCustomIDRequest..ctor methodPointer
static void* g_miLoginCustomCtor = NULL;     // its MethodInfo*
// [repack85] Fresh per-install PlayFab CustomId. The old hardcoded shared
// CustomId (same for every mod user) accumulated
// failed integrity verdicts and got flagged server-side -> Photon plugin
// kicks on room join (DisconnectByServerLogic ~5s after JoinRoom, logs
// 17/19) even with otherwise-working builds (incl. exact repack76 backup).
// Persist a random CustomId in the app files dir: stable per install,
// unique per device/install, clean integrity history.
static std::string _OctoCustomId85()
{
    static std::string cached;
    if (!cached.empty()) return cached;
    const char* path = "/data/data/com.SimpleSandbox2/files/octo_cid85.txt";
    {
        FILE* f = fopen(path, "r");
        if (f) { char buf[64]; if (fgets(buf, sizeof(buf), f)) { cached = buf; while (!cached.empty() && (cached.back()=='\n'||cached.back()=='\r'||cached.back()==' ')) cached.pop_back(); } fclose(f); }
    }
    if (cached.size() < 8)
    {
        uint64_t x = (uint64_t)std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::high_resolution_clock::now().time_since_epoch()).count();
        x ^= (uint64_t)(uintptr_t)&cached * 0x9E3779B97F4A7C15ULL;
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        uint64_t r = x * 0x2545F4914F6CDD1DULL;
        char buf[48];
        snprintf(buf, sizeof(buf), "a_%llu", (unsigned long long)(r % 9000000000000000000ULL + 1000000000000000000ULL));
        cached = buf;
        FILE* f = fopen(path, "w");
        if (f) { fputs(cached.c_str(), f); fclose(f); }
    }
    return cached;
}
void _PlayFabClientAPI_LoginWithAndroidDeviceID(uintptr_t request, uintptr_t resultCallback, uintptr_t errorCallback, uintptr_t customData, uintptr_t extraHeaders)
{
    LOGI("[OctoHook] PlayFab LoginWithAndroidDeviceID hook HIT request=%p -> substituting CustomID login", (void*)request);
    // OctoHook repack15: PlayFab login logic ported from the ORIGINAL source
    // (admin account via LoginWithCustomID, previously commented out with
    // old-version offsets), remapped to 1.9.66 from the dump:
    //   LoginWithCustomIDRequest: CreateAccount Nullable<bool> +0x18,
    //   CustomId +0x20, InfoRequestParameters +0x38; .ctor RVA 0x3D5C800.
    //   GetPlayerCombinedInfoRequestParams: ten bool flags at +0x10..+0x19.
    // Signing in with the fixed CustomId yields a real PlayFab session
    // (PlayFabId + ticket), so the game proceeds into Photon with auth.
    // Falls back to the game's Android-device guest login below if the
    // CustomID entry points could not be resolved.
    if (LoginWithCustomIDRequest_class != NULL && g_LoginWithCustomIDFn != NULL)
    {
        Il2CppObject* custReq = API::il2cpp_object_new(LoginWithCustomIDRequest_class);
        if (custReq != NULL)
        {
            if (g_LoginCustomCtorFn != NULL)
                ((void(*)(Il2CppObject*, void*))g_LoginCustomCtorFn)(custReq, g_miLoginCustomCtor);
            else
                ((void(*)(Il2CppObject*, void*))(libaddress + _RelOff(0xC2B2AE3D2401234FULL)))(custReq, NULL);

            uintptr_t cr = (uintptr_t)custReq;
            *(bool*)(cr + 0x18) = true; // CreateAccount hasValue
            *(bool*)(cr + 0x19) = true; // CreateAccount value
            *(Il2CppString**)(cr + 0x20) = API::il2cpp_string_new(_OctoCustomId85().c_str()); // [repack85] fresh per-install CustomId

            if (GetPlayerCombinedInfoRequestParams_class != NULL)
            {
                Il2CppObject* info = API::il2cpp_object_new(GetPlayerCombinedInfoRequestParams_class);
                if (info != NULL)
                {
                    uintptr_t ip = (uintptr_t)info;
                    for (int i = 0; i < 10; i++)
                        *(bool*)(ip + 0x10 + i) = true; // all Get* flags incl. virtual currency
                    *(Il2CppObject**)(cr + 0x38) = info;
                }
            }

            if (g_miGetTitleId != NULL)
            {
                Il2CppString* settingsTitle = ((Il2CppString*(*)(void*))(libaddress + _RelOff(0xC2B2AE3D241F8367ULL)))(g_miGetTitleId);
                LOGI("[OctoHook] PlayFab CUSTOMID login TitleId(settings)=%s",
                     settingsTitle ? to_string(settingsTitle).c_str() : "<null>");
            }
            LOGI("[OctoHook] PlayFab CUSTOMID admin login CustomId=%s", _OctoCustomId85().c_str());
            ((void(*)(uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, void*))g_LoginWithCustomIDFn)(
                cr, resultCallback, errorCallback, customData, extraHeaders, g_miLoginWithCustomID);
            LOGI("[OctoHook] PlayFab CUSTOMID login: LoginWithCustomIDFn returned (async enqueue done)");
            return;
        }
    }
    LOGI("[OctoHook] CustomID login unavailable (class/fn null), falling back to Android guest");

    // OctoHook fix (guest login): do NOT replace AndroidDeviceId with a random
    // "AccounIDx" value. That logs into a brand-new guest account (zero coins/crystals)
    // instead of the guest tied to the real deviceUniqueIdentifier. Keep the game's
    // request untouched, only force CreateAccount correctly:
    // Nullable<bool> layout is { hasValue @+0, value @+1 } -- old code set only hasValue.
    if (request)
    {
        Il2CppString* devId = *(Il2CppString**)(request + OFF_LoginAndroid_DeviceId);
        if (devId == NULL || to_string(devId).empty())
        {
            // Empty deviceUniqueIdentifier (some devices/emulators) makes
            // PlayFab reject the guest login. Fall back to a stable id.
            LOGI("[OctoHook] PlayFab Android guest login: empty deviceId, using fallback");
            devId = API::il2cpp_string_new("octohook-guest-device-001");
            *(Il2CppString**)(request + OFF_LoginAndroid_DeviceId) = devId;
        }
        else if (Menu.Game.bDeviceIdSpoof && to_string(devId) == "t.me/octohookv2")
        {
            // [repack122] spoofed id must not become a shared PlayFab guest:
            // keep the login tied to this install's CustomId instead.
            LOGI("[OctoHook] PlayFab Android guest login: deviceId is spoofed, using per-install CustomId");
            devId = API::il2cpp_string_new(_OctoCustomId85().c_str());
            *(Il2CppString**)(request + OFF_LoginAndroid_DeviceId) = devId;
        }
        *(bool*)(request + OFF_LoginAndroid_CreateAccount) = true;     // hasValue
        *(bool*)(request + OFF_LoginAndroid_CreateAccount + 1) = true; // value
        LOGI("[OctoHook] PlayFab Android guest login deviceId=%s createAccount=1",
             devId ? to_string(devId).c_str() : "<null>");
    }

    // OctoHook repack13 diag: which TitleId will the SDK use (request field
    // +0x58 wins, else PlayFabSettings.TitleId), and who are the callbacks.
    if (request)
    {
        Il2CppString* reqTitle = *(Il2CppString**)(request + 0x58);
        Il2CppString* settingsTitle = NULL;
        if (g_miGetTitleId != NULL)
            settingsTitle = ((Il2CppString*(*)(void*))(libaddress + _RelOff(0xC2B2AE3D241F8367ULL)))(g_miGetTitleId);
        LOGI("[OctoHook] PlayFab login TitleId request=%s settings=%s",
             reqTitle ? to_string(reqTitle).c_str() : "<null>",
             settingsTitle ? to_string(settingsTitle).c_str() : "<null>");
    }
    if (resultCallback)
        LOGI("[OctoHook] resultCallback=%p target=%p method=%p", (void*)resultCallback,
             *(void**)(resultCallback + 0x10), *(void**)(resultCallback + 0x18));
    if (errorCallback)
        LOGI("[OctoHook] errorCallback=%p target=%p method=%p", (void*)errorCallback,
             *(void**)(errorCallback + 0x10), *(void**)(errorCallback + 0x18));

    PlayFabClientAPI_LoginWithAndroidDeviceID(request, resultCallback, errorCallback, customData, extraHeaders);
}

bool _PlayerPrefs_HasKey(Il2CppString* key)
{
    if (key != NULL)
    {
        auto str = to_string(key);

        if (str.find("Ads_Block") != std::string::npos || str.find("Vip") != std::string::npos)
        {
            return true;
        }
    }
    return PlayerPrefs_HasKey(key);
}

void (*BaseManager_MovementLogicRPC)(uintptr_t, uintptr_t, uintptr_t, uintptr_t);
void _BaseManager_MovementLogicRPC(uintptr_t instance, uintptr_t data, uintptr_t info, uintptr_t mi)
{
    // repack53: MovementLogicRPC(object[], PhotonMessageInfo) @0x2112FCC
    // starts a delayed validation coroutine on the receiving client
    // (helper @0x21122F4 -> StartCoroutine). Old hook never installed:
    // find_method(..., "MovementLogicRPC", 1) but real param count = 2.
    if (Menu.Game.bAntiKicked)
    {
        static std::atomic<int> blk{0};
        int n = blk.fetch_add(1);
        if (n < 20) LOGI("[Fix] AntiKick BLOCKED MovementLogicRPC #%d", n);
        return;
    }
    BaseManager_MovementLogicRPC(instance, data, info, mi);
}

/*
static std::map<int, std::vector<std::tuple<long long, std::string>>> s_PlayersBlackListChat;
static std::vector<std::string> s_Messages;
static std::vector<int> s_PlayersInBlackList;
void (*BaseManager_MessageMain)(uintptr_t, uint8_t, Il2CppString*);
void _BaseManager_MessageMain(uintptr_t instance, uint8_t playerID, Il2CppString* message)
{
    if (Menu.AntiCheat.bSpammerChat)
        return;

    s_PlayersBlackListChat[playerID].emplace_back(getTimestamp(), to_string(message));

    if (s_PlayersBlackListChat[playerID].size() > 10)
    {
        auto& vector = s_PlayersBlackListChat[playerID];
        size_t lenght = vector.size();

        long long firstMessage = std::get<0>(vector[0]);
        long long lastMessage = std::get<0>(vector[lenght - 1]);

        if ((firstMessage - lastMessage) < 2)
        {
            LOGE("[!] Add in black list: %d", (int)playerID);
        }
        return;
    }

    BaseManager_MessageMain(instance, playerID, message);
}
*/

uintptr_t (*Instantiate)(Il2CppString* prefabName, Vector3 position, uintptr_t rotation, int group, uintptr_t data);
uintptr_t _Instantiate(Il2CppString* prefabName, Vector3 position, uintptr_t rotation, int group, uintptr_t data)
{
    LOGE("Player: %s", to_string(prefabName).c_str());
    return Instantiate(prefabName, position, rotation, group, data);
}

static const MethodInfo* PhotonNetwork_get_AppVersion = NULL;

// repack26: post-login stage flags (dumped on timers from IsClientLoggedIn)
static std::atomic<bool> g_stageCombinedInfoApi{false};
static std::atomic<bool> g_stageCombinedInfoHandler{false};
static std::atomic<bool> g_stagePhotonTokenApi{false};
static std::atomic<bool> g_stagePhotonTokenHandler{false};
static std::atomic<bool> g_stagePhotonConnect{false};

bool (*PhotonNetwork_ConnectUsingSettings)(uintptr_t appSettings, bool startInOfflineMode);
bool _PhotonNetwork_ConnectUsingSettings(uintptr_t appSettings, bool startInOfflineMode)
{
    g_stagePhotonConnect = true;
    // OctoHook fix: do not overwrite AppVersion with "13" (unverified old value --
    // a wrong Photon AppVersion puts the client in an empty room version).
    // The game sets AppId/AppVersion itself in connTail from PhotonServerSettings.
    if (appSettings)
    {
        Il2CppString* appId = *(Il2CppString**)(appSettings + 0x10); // AppIdRealtime
        Il2CppString* appVer = *(Il2CppString**)(appSettings + OFF_AppSettings_AppVersion);
        Il2CppString* region = *(Il2CppString**)(appSettings + 0x40); // repack44: FixedRegion
        LOGI("[OctoHook] Photon ConnectUsingSettings(AppSettings) appId=%s appVersion=%s region=%s offline=%d",
             appId ? to_string(appId).c_str() : "<null>",
             appVer ? to_string(appVer).c_str() : "<null>",
             region ? to_string(region).c_str() : "<null>", (int)startInOfflineMode);
    }

    // bool result = PhotonNetwork_ConnectUsingSettings(appSettings, startInOfflineMode);

    // Il2CppString* version = invoke<Il2CppString*>(PhotonNetwork_get_AppVersion, NULL);
    // while (version == NULL)
    //     version = invoke<Il2CppString*>(PhotonNetwork_get_AppVersion, NULL);
    //
    // LOGI("[+] AppVersion: %s", to_string(version).c_str());
    //
    // LOGE("[+] AppVersion: %s", to_string(*(Il2CppString**)(appSettings + 0x18)).c_str());
    // LOGE("[+] AppID: %s", to_string(*(Il2CppString**)(appSettings + 0x8)).c_str());
    
    return PhotonNetwork_ConnectUsingSettings(appSettings, startInOfflineMode);
}

// repack51: God Mode fix. Old impl: one-shot ObscuredBool write via
// reflection GetComponent on checkbox toggle (silent fail in MP,
// overwritten on respawn); damage hook was commented out. Now hook
// PlayerHealth.TakeDamage(float,Vector3,byte) @0x264F528 (RPC entry)
// and skip damage for local player while god on.
// repack52: CORRECT local check. Repack51 bugs: used pvCache@+0x10 /
// IsMine@+0x40 (old-layout); real 1.9.66: pvCache@+0x20 (dump
// MonoBehaviourPun), IsMine backing@+0x68 (dump PhotonView). Wrong
// check matched enemies -> god on others; ptr-cache via PlayerSetup
// +0x60 is a Vector3 field (garbage) -> lost after death. Stateless
// IsMine check fixes both. Flamethrower/int tick entries hooked too.
static bool _GodIsMine42(void* th)
{
    if (th == NULL) return false;
    uintptr_t pv = *(uintptr_t*)((char*)th + OFF_PvCache); // 0x20
    return pv && *(bool*)(pv + OFF_PhotonView_IsMine);     // 0x68
}
static void (*g_orig_TakeDamageGod)(void*, float, Vector3, uint8_t, void*);
static std::atomic<int> g_godBlockLog{0};
static std::atomic<int> g_godHitLog{0};
static void _PlayerHealth_TakeDamageGod(void* th, float dmg, Vector3 pos, uint8_t b, void* mi)
{
    bool mine = _GodIsMine42(th);
    int hn = g_godHitLog.fetch_add(1);
    if (hn < 25) LOGI("[Fix] TakeDamage(byte) hit th=%p mine=%d god=%d dmg=%f", th, (int)mine, (int)Menu.Player.bGodMod, dmg);
    if (Menu.Player.bGodMod && mine)
    {
        s_localPlayerHealth = (uintptr_t)th;
        int n = g_godBlockLog.fetch_add(1);
        if (n < 30 || (n % 200) == 0) LOGI("[Fix] GOD blocked TakeDamage(byte) dmg=%f #%d", dmg, n);
        return;
    }
    g_orig_TakeDamageGod(th, dmg, pos, b, mi);
}
static void (*g_orig_TakeDamageIntGodA)(void*, int, Vector3, void*, void*);
static void _PlayerHealth_TakeDamageIntGodA(void* th, int dmg, Vector3 pos, void* pl, void* mi)
{
    bool mine = _GodIsMine42(th);
    int hn = g_godHitLog.fetch_add(1);
    if (hn < 25) LOGI("[Fix] TakeDamage(intA) hit th=%p mine=%d god=%d dmg=%d", th, (int)mine, (int)Menu.Player.bGodMod, dmg);
    if (Menu.Player.bGodMod && mine)
    {
        s_localPlayerHealth = (uintptr_t)th;
        int n = g_godBlockLog.fetch_add(1);
        if (n < 30 || (n % 200) == 0) LOGI("[Fix] GOD blocked TakeDamage(intA) dmg=%d #%d", dmg, n);
        return;
    }
    g_orig_TakeDamageIntGodA(th, dmg, pos, pl, mi);
}
static void (*g_orig_TakeDamageIntGodB)(void*, int, Vector3, void*, void*);
static void _PlayerHealth_TakeDamageIntGodB(void* th, int dmg, Vector3 pos, void* pl, void* mi)
{
    bool mine = _GodIsMine42(th);
    int hn = g_godHitLog.fetch_add(1);
    if (hn < 25) LOGI("[Fix] TakeDamage(intB) hit th=%p mine=%d god=%d dmg=%d", th, (int)mine, (int)Menu.Player.bGodMod, dmg);
    if (Menu.Player.bGodMod && mine)
    {
        s_localPlayerHealth = (uintptr_t)th;
        int n = g_godBlockLog.fetch_add(1);
        if (n < 30 || (n % 200) == 0) LOGI("[Fix] GOD blocked TakeDamage(intB) dmg=%d #%d", dmg, n);
        return;
    }
    g_orig_TakeDamageIntGodB(th, dmg, pos, pl, mi);
}
static void (*g_orig_TakeDamageFloatGod1)(void*, float, Vector3, void*);
static void _PlayerHealth_TakeDamageFloatGod1(void* th, float dmg, Vector3 pos, void* mi)
{
    if (Menu.Player.bGodMod && _GodIsMine42(th))
    {
        s_localPlayerHealth = (uintptr_t)th;
        int n = g_godBlockLog.fetch_add(1);
        if (n < 30 || (n % 200) == 0) LOGI("[Fix] GOD blocked TakeDamage(float1) dmg=%f #%d", dmg, n);
        return;
    }
    g_orig_TakeDamageFloatGod1(th, dmg, pos, mi);
}
static void (*g_orig_TakeDamageFloatGod2)(void*, float, Vector3, void*);
static void _PlayerHealth_TakeDamageFloatGod2(void* th, float dmg, Vector3 pos, void* mi)
{
    if (Menu.Player.bGodMod && _GodIsMine42(th))
    {
        s_localPlayerHealth = (uintptr_t)th;
        int n = g_godBlockLog.fetch_add(1);
        if (n < 30 || (n % 200) == 0) LOGI("[Fix] GOD blocked TakeDamage(float2) dmg=%f #%d", dmg, n);
        return;
    }
    g_orig_TakeDamageFloatGod2(th, dmg, pos, mi);
}
static void (*g_orig_TakeDamageFloatGod3)(void*, float, Vector3, void*);
static void _PlayerHealth_TakeDamageFloatGod3(void* th, float dmg, Vector3 pos, void* mi)
{
    if (Menu.Player.bGodMod && _GodIsMine42(th))
    {
        s_localPlayerHealth = (uintptr_t)th;
        int n = g_godBlockLog.fetch_add(1);
        if (n < 30 || (n % 200) == 0) LOGI("[Fix] GOD blocked TakeDamage(float3) dmg=%f #%d", dmg, n);
        return;
    }
    g_orig_TakeDamageFloatGod3(th, dmg, pos, mi);
}
static void (*g_orig_PlayerHealthAwakeGod)(void*, void*);
static void _PlayerHealth_AwakeGod(void* th, void* mi)
{
    g_orig_PlayerHealthAwakeGod(th, mi);
    if (th != NULL && _GodIsMine42(th)) // repack52: cache local health on spawn/respawn Awake
    {
        s_localPlayerHealth = (uintptr_t)th;
        LOGI("[Fix] GodMode local PlayerHealth cached %p (Awake)", th);
        if (Menu.Player.bGodMod && ObscuredBool_ObscuredBool != NULL)
            ObscuredBool_ObscuredBool(s_localPlayerHealth + OFF_PlayerHealth_GodModeBool, false);
    }
}

uintptr_t (*PlayerShooter_DelayAction)(uintptr_t, float, uintptr_t);
uintptr_t _PlayerShooter_DelayAction(uintptr_t inst, float delay, uintptr_t action)
{
    // repack55: post-shot lockout coroutine factory @0x22B1B28 (float, Action).
    // Callers: AEE60 (cats 21/22) 0.25s, AF134 (cat 14) 0.25s, AFC44 (generic
    // cats) 1.15s. With Firerate on, collapse delay so the re-enable Action
    // fires almost immediately instead of capping the fire rate.
    if (Menu.Weapon.bFireRate) delay = 0.01f;
    return PlayerShooter_DelayAction(inst, delay, action);
}

bool (*PlayerShooter_RpcRateLimit)(uintptr_t, uintptr_t);
bool _PlayerShooter_RpcRateLimit(uintptr_t inst, uintptr_t str)
{
    // repack55: @0x22A9314 queue limiter (Queue<float> shooter+0x110,
    // window 0.8s, limit >3). FireGrenadeRPC/FireBazooka/FireKunaiRPC/
    // FireFlareRPC heads: if (RpcRateLimit(...)) return; // blocked
    // With Firerate on, never block (local) projectile spawns.
    if (Menu.Weapon.bFireRate) return false;
    return PlayerShooter_RpcRateLimit(inst, str);
}

void (*PlayerShooter_Update)(uintptr_t);
void _PlayerShooter_Update(uintptr_t instance)
{
    uintptr_t pvCache = *(uintptr_t*)(instance + OFF_PvCache);
    if (pvCache && *(bool*)(pvCache + OFF_PhotonView_IsMine) && Menu.Weapon.bAimBot)
    {
        uintptr_t camera = ((uintptr_t(*)(void))(libaddress + RVA_Camera_get_main))();
        if (camera)
        {
            auto target = getPlayerDir(camera, s_PlayerNetworkLocalPlayer, Menu.Weapon.fov);
            if (target)
            {
                uintptr_t Animator = *(uintptr_t*)(target + OFF_BlPlayerSetup_Animator);

                uintptr_t targetHeadTransform = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator, 10);

                uintptr_t Animator2 = *(uintptr_t*)(s_PlayerNetworkLocalPlayer + OFF_BlPlayerSetup_Animator);

                uintptr_t transform2 = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator2, 10);

                Vector3 position = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(targetHeadTransform);
                Vector3 localPosition2 = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(transform2);

                Vector3 dir = Vector3::Normalized(position - localPosition2);

                uintptr_t ShotDirectionTransform = *(uintptr_t*)(instance + OFF_Shooter_ShotDirectionTransform);

                ((void (*)(uintptr_t, Quaternion))(Transform_set_rotation->methodPointer))(ShotDirectionTransform, Quaternion::LookRotation(dir));
            }
        }
    }
    // ((void (*)(uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2654C47FULL)))(instance);
    // ((void (*)(uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2654A373ULL)))(instance);
    // ((void (*)(uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2654BFDBULL)))(instance);

    // 1.9.66 port: firerate is applied via the WeaponData fire-interval field below.
    // ((void (*)(uintptr_t))(libaddress + _RelOff(0xC2B2AE3D2654585BULL)))(instance);


    // *(bool*)(instance + 0x2c) = true;
    // *(bool*)(instance + 0x38) = true;

    if (instance)
    {
        uintptr_t pvCache = *(uintptr_t*)(instance + OFF_PvCache);
        if (Menu.Player.bGodMod && s_localPlayerHealth != NULL && ObscuredBool_ObscuredBool != NULL) // repack52: per-frame write to Awake-cached local health
            ObscuredBool_ObscuredBool(s_localPlayerHealth + OFF_PlayerHealth_GodModeBool, false);

        uintptr_t WeaponData = *(uintptr_t*)(instance + OFF_Shooter_WeaponData);
        if (WeaponData && pvCache && *(bool*)(pvCache + OFF_PhotonView_IsMine))
        {
            // 1.9.66 port: field writes instead of the old per-frame method calls
            // (whose identities could not be re-verified in the obfuscated dump).
            if (Menu.Weapon.bInfinityBullet && CryptoInt_CryptoInt != NULL)
            {
                CryptoInt_CryptoInt(WeaponData + OFF_WeaponData_Crypto2_MaxBullet, 2); // max bullet
                CryptoInt_CryptoInt(WeaponData + OFF_WeaponData_Crypto3_CurrentBullet, 2); // current bullet
            }

            // NOTE: no ObscuredFloat(WeaponData+0x44, 0.01f) write here anymore.
            // That field is the shot interval, and the fire dispatcher
            // (0x22ABE08) skips firing when interval <= 0.08 -- writing 0.01
            // made ALL weapons stop shooting (user-reported bug). Fire rate
            // is done via the method call below instead (old-source logic).

            // Weapon damage via CryptoInt field #1 (old source: CryptoInt(WeaponData+0xC, 100)).
            if (Menu.Weapon.bDamage && CryptoInt_CryptoInt != NULL)
                CryptoInt_CryptoInt(WeaponData + OFF_WeaponData_Crypto1_Damage, Menu.Weapon.damage);

            // repack54: Firerate via interval field (WeaponData+0x44
            // ObscuredFloat). Old per-frame dispatch call (0x22ABE08)
            // auto-fired without trigger and dispatch paces itself by
            // interval anyway -> normal rate. 0.085 > 0.08 anti-tamper
            // gate (@0x22ABFF4 fcmp/b.ls: <=0.08 blocks the shot).
            // Orig Update calls dispatch only while trigger held.
            {
                static uintptr_t s_frWD = 0;
                static float s_frOrig = -1.0f;
                if (Menu.Weapon.bFireRate && ObscuredFloat_ObscuredFloat != NULL)
                {
                    if (s_frWD != WeaponData)
                    {
                        if (s_frWD != 0 && s_frOrig > 0)
                            ObscuredFloat_ObscuredFloat(s_frWD + OFF_WeaponData_FireInterval, s_frOrig);
                        s_frWD = WeaponData;
                        s_frOrig = ((float (*)(uintptr_t))(libaddress + RVA_ObscuredFloat_opImplicit_toFloat))(WeaponData + OFF_WeaponData_FireInterval);
                        LOGI("[Fix] Firerate on: weaponData=%p origInterval=%f -> 0.085", (void*)WeaponData, s_frOrig);
                    }
                    ObscuredFloat_ObscuredFloat(WeaponData + OFF_WeaponData_FireInterval, 0.085f);

                    // repack55: force the shot timer while the trigger is
                    // held on the plain (non-aim) branch. Every fire method
                    // paces by shooterTimer(+0x54) >= interval and resets it
                    // to 0 on a shot; timer=10 passes ANY interval check,
                    // incl. special/throwable/RPG paths and second checks
                    // (AFDD8/AFAEC). Orig Update adds deltaTime on top.
                    // Gate +0x4C==false keeps the ADS lerp branch (which
                    // reuses the timer vs WeaponData+0x8C) untouched; there
                    // the 0.085 interval + hooks above already apply.
                    if (!*(bool *)(instance + OFF_Shooter_Field4C) && *(bool *)(instance + OFF_Shooter_FireTrigger))
                    {
                        *(float *)(instance + OFF_Shooter_Timer) = 10.0f;
                        static bool s_timerLogged = false;
                        if (!s_timerLogged) { s_timerLogged = true; LOGI("[Fix] Firerate timer force active"); }
                    }
                }
                else if (s_frOrig > 0 && s_frWD == WeaponData && ObscuredFloat_ObscuredFloat != NULL)
                {
                    ObscuredFloat_ObscuredFloat(WeaponData + OFF_WeaponData_FireInterval, s_frOrig);
                    LOGI("[Fix] Firerate off: restored interval=%f", s_frOrig);
                    s_frWD = 0;
                    s_frOrig = -1.0f;
                }
            }
        }
    }

    // OctoHook repack18: fire rate via the OLD-SOURCE mechanism. The original
    // source called the shooter's fire method (old RVA 0x180B0E0) every frame
    // when bFireRate was on, bypassing Update's pacing. 1.9.66 equivalent
    // identified in the dump: PlayerShooter private void() @0x22ABE08 -- it
    // contains the interval gate (WeaponData+0x44 > 0.08), the ammo checks
    // and the per-weapon-type fire dispatch (0x22AD880/0x22AEC4C/0x22AEE60/
    // 0x22AFDD8/0x22ADFA4/0x22AF134), and Update() calls it when firing.
    // repack54: per-frame dispatch call REMOVED (auto-fired without
    // trigger; dispatch paces by interval anyway). Firerate now via
    // interval field write above (0.085 > 0.08 gate).

    PlayerShooter_Update(instance);
}

void (*PlayerCharacterController_LateUpdate)(uintptr_t);

static std::string _OctoStr95(Il2CppString* s)
{
    if (!s) return "";
    int32_t len = *(int32_t*)((uintptr_t)s + 0x10);
    const uint16_t* ch = (const uint16_t*)((uintptr_t)s + 0x14);
    std::string out;
    for (int32_t i = 0; i < len; i++)
    {
        uint32_t c = ch[i];
        if (c >= 0xD800 && c <= 0xDBFF && i + 1 < len && ch[i + 1] >= 0xDC00 && ch[i + 1] <= 0xDFFF)
            c = 0x10000 + ((c - 0xD800) << 10) + (ch[++i] - 0xDC00);
        if (c < 0x80) out += (char)c;
        else if (c < 0x800) { out += (char)(0xC0 | (c >> 6)); out += (char)(0x80 | (c & 0x3F)); }
        else if (c < 0x10000) { out += (char)(0xE0 | (c >> 12)); out += (char)(0x80 | ((c >> 6) & 0x3F)); out += (char)(0x80 | (c & 0x3F)); }
        else { out += (char)(0xF0 | (c >> 18)); out += (char)(0x80 | ((c >> 12) & 0x3F)); out += (char)(0x80 | ((c >> 6) & 0x3F)); out += (char)(0x80 | (c & 0x3F)); }
    }
    return out;
}

static void _OctoRefreshLocalNametag104(); // [repack104] fwd
static void _OctoSetNick95(const std::string& name)
{
    if (!libaddress) return;
    uintptr_t player = ((uintptr_t(*)(void*))(libaddress + RVA_PhotonNetwork_get_LocalPlayer))(NULL);
    if (!player) return;
    Il2CppString* ns = API::il2cpp_string_new(name.c_str());
    ((void(*)(uintptr_t, Il2CppString*, void*))(libaddress + RVA_Player_set_NickName))(player, ns, NULL);
    _OctoRefreshLocalNametag104(); // [repack104] update overhead nametag now
}

static void _OctoTankFreezeAmmo105(uintptr_t inst); // [repack105] fwd (tank ammo freeze)
void _PlayerCharacterController_LateUpdate(uintptr_t instance)
{
    // [repack95] InfJump: clear ALL jump gates AFTER PCC.Update consumed them
    // (dispatcher @0x214BB1C needs +528/+705/+706/+707 == false, stage +584).
    if (Menu.Game.bInfJump && s_PlayerNetworkLocalPlayer && instance == *(uintptr_t*)(s_PlayerNetworkLocalPlayer + 0x38))
    {
        *(bool*)(instance + 132) = true;
        *(bool*)(instance + 528) = false;
        *(bool*)(instance + 705) = false;
        *(bool*)(instance + 706) = false;
        *(bool*)(instance + 707) = false;
        if (ObscuredBool_ObscuredBool) ObscuredBool_ObscuredBool(instance + 708, false); // [repack98] obscured jump-used gate
        *(int*)(instance + 584) = 0;
    }
    ObscuredFloat_ObscuredFloat(instance + OFF_PCC_Speed1, 5.0f + Menu.Player.speed);
    ObscuredFloat_ObscuredFloat(instance + OFF_PCC_Speed2, 3.0f + Menu.Player.speed);

    // [repack75] PCC derives from TankController (via Class26): refill its
    // ammo counters here so Tank infinity bullet works on the player
    // character/tank even when its ShootLogic override bypasses the base
    // TankController.Update hook.
    if (Menu.tank.bInfinityBullet && CryptoInt_CryptoInt != NULL)
    {
        _OctoTankFreezeAmmo105(instance); // [repack105] freeze snapshot
    }

    uintptr_t CharacterMovement = *(uintptr_t*)(instance + OFF_PCC_CharacterMovement); // candidate (unused block below)
    if (CharacterMovement)
    {
        // Para whallhack
        /*
        uintptr_t BaseGroundDetection = *(uintptr_t*)(CharacterMovement + 0x78);
        if (BaseGroundDetection)
        {
            auto groundCollider = ((uintptr_t(*)(uintptr_t))(libaddress + _RelOff(0xC2B2AE3D26E8A9ABULL)))(BaseGroundDetection);
            if (groundCollider)
            {
                ((void(*)(uintptr_t, bool))(libaddress + RVA_Collider_set_enabled))(groundCollider, false);
            }
        }
        */
    }

    /// disable water
    // *(int *)(instance + 0x1d4) = 0;

    PlayerCharacterController_LateUpdate(instance);
}

void (*BaseManager_Start)(uintptr_t);
void _BaseManager_Start(uintptr_t instance)
{
    BaseManager_Start(instance);

    UnlockAllCatalogItens();

    Il2CppObject* localPlayer = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
    if (localPlayer != NULL)
    {
        SetPlayerSkin(localPlayer, static_cast<int16_t>(Menu.Player.skinID));

        // auto hashtable = il2cpp_object_new(Hashtable);
        // invoke<Il2CppObject*>(Hashtable_set_Item, hashtable, il2cpp_string_new("p"), il2cpp_string_new("#####"));
        // invoke<Il2CppObject*>(Hashtable_set_Item, hashtable, il2cpp_string_new("a"), il2cpp_string_new("#####"));

        // SetPlayerHashtable(localPlayer, hashtable);
    }

    *(int*)(instance + OFF_BaseManager_ModeInt) = 1;
}

// [repack87] Local-player test via the Photon chain (PlayerSetup+0x28 ->
// PlayerNetwork+0xA0 PhotonView -> +0x80 Owner -> +0x1C PhotonPlayer.IsLocal).
// The legacy PlayerSetup bool @+0x48 is NOT IsLocal on this build (Start
// never reads it); trusting it left s_PlayerNetworkLocalPlayer unset, which
// silently killed ESP (early-out), InfJump, spinbot and sky features.
static bool _OctoIsLocalSetup(uintptr_t inst)
{
    if (!inst)
        return false;
    uintptr_t pn = *(uintptr_t*)(inst + OFF_BlPlayerSetup_PlayerNetwork);
    uintptr_t pv = pn ? *(uintptr_t*)(pn + OFF_PlayerNetwork_PhotonView) : 0;
    uintptr_t owner = pv ? *(uintptr_t*)(pv + OFF_PhotonView_Owner) : 0;
    if (owner)
        return *(bool*)(owner + OFF_PhotonPlayer_IsLocal);
    return false; // not wired yet; LateUpdate promotion re-checks every frame
}


// ============================================================================
// [cam131] Camera Hack -- everybody's camera switches to MY view.
//
// PUN rule: only the owner of a PhotonView serializes it. PhotonView's
// OwnershipTransfer is Fixed in this build, so we claim every remote
// PlayerNetwork view directly (owner fields) and tell the other clients via
// PunEvent.OwnershipUpdate (212). From then on their client stops writing
// their own body and reads ours, and because their camera rides on their
// body they end up seeing exactly what we see. Their own movement input dies
// together with the ownership (their controller no longer owns the view).
// ============================================================================
struct Cam131Slot
{
    uintptr_t setup;
    uintptr_t pn;
    uintptr_t pv;
    int origOwner;
    bool claimed;
    int lastIncoming;   // [cam133] incoming counter snapshot
    int escFrame;       // [cam133] last escalation frame
    int stage;          // [cam133] retransfer rounds
    bool triedMaster;   // [cam133] SetMasterClient attempted
};

static std::vector<Cam131Slot> g_cam131;
static Vector3 g_cam131Pos;
static Quaternion g_cam131Rot;
static bool g_cam131PoseOk = false;
static int g_cam131MyActor = 0;
static uintptr_t g_cam131LocalPlayerObj = 0;
static int g_cam131Frame = 0;
static Il2CppClass* g_sendOpts131 = NULL; // [cam131] ExitGames.Client.Photon.SendOptions

// [cam132] receive-side evidence: if a hijacked view still delivers incoming
// state, the victim's client never gave up ownership.
static void (*PhotonView_DeserializeView_orig132)(uintptr_t, uintptr_t, uintptr_t) = NULL;
static int g_cam131Incoming132 = 0;
static int g_cam131Lost132 = 0;

static void _PhotonView_DeserializeView132(uintptr_t instance, uintptr_t stream, uintptr_t info)
{
    for (size_t i = 0; i < g_cam131.size(); i++)
    {
        if (g_cam131[i].pv == instance)
        {
            g_cam131Incoming132++;
            LOGI("[Cam132] incoming state for hijacked view=%d (they still write)", *(int*)(instance + OFF_PhotonView_ViewId));
            break;
        }
    }
    if (PhotonView_DeserializeView_orig132)
        PhotonView_DeserializeView_orig132(instance, stream, info);
}

// [cam134] PhotonTransformView control instances of the hijacked players.
// Owned components do not know their PhotonView, so we index them once per
// frame from PlayerNetwork+0x90 and look the pointer up inside the hook.
struct Cam134Ctrl
{
    uintptr_t posCtrl;
    uintptr_t rotCtrl;
    uintptr_t pn;
};
static std::vector<Cam134Ctrl> g_cam134;

static uintptr_t _Cam134Owner(uintptr_t ctrl, bool rotation)
{
    for (size_t i = 0; i < g_cam134.size(); i++)
        if ((rotation ? g_cam134[i].rotCtrl : g_cam134[i].posCtrl) == ctrl)
            return g_cam134[i].pn;
    return 0;
}

static bool _Cam134Active(uintptr_t stream)
{
    return Menu.Game.bBreakPlayers && g_cam131PoseOk && stream &&
           *(bool*)(stream + 0x24) /* PhotonStream.IsWriting */;
}

static void (*PTVPos_OnSerialize_orig134)(uintptr_t, Vector3, uintptr_t, uintptr_t) = NULL;
static void _PTVPos_OnSerialize134(uintptr_t instance, Vector3 pos, uintptr_t stream, uintptr_t info)
{
    // [cam136] pose injection removed on purpose: it is what dragged the victim
    // (and their held items) onto our position. Break Physgun only takes the
    // view over, it never rewrites the transform values.
    if (PTVPos_OnSerialize_orig134)
        PTVPos_OnSerialize_orig134(instance, pos, stream, info);
}

static void (*PTVRot_OnSerialize_orig134)(uintptr_t, Quaternion, uintptr_t, uintptr_t) = NULL;
static void _PTVRot_OnSerialize134(uintptr_t instance, Quaternion rot, uintptr_t stream, uintptr_t info)
{
    // [cam136] rotation injection removed as well (see above).
    if (PTVRot_OnSerialize_orig134)
        PTVRot_OnSerialize_orig134(instance, rot, stream, info);
}

// refresh the control index for one player (called from the tick)
static void _Cam134Track(uintptr_t pn, uintptr_t classic)
{
    if (!pn || !classic)
        return;
    uintptr_t pos134 = *(uintptr_t*)(classic + OFF_PTVClassic_PositionControl);
    uintptr_t rot134 = *(uintptr_t*)(classic + OFF_PTVClassic_RotationControl);
    for (size_t i = 0; i < g_cam134.size(); i++)
    {
        if (g_cam134[i].pn == pn)
        {
            g_cam134[i].posCtrl = pos134;
            g_cam134[i].rotCtrl = rot134;
            return;
        }
    }
    Cam134Ctrl c;
    c.posCtrl = pos134;
    c.rotCtrl = rot134;
    c.pn = pn;
    g_cam134.push_back(c);
}

static Cam131Slot* _Cam131Find(uintptr_t pn)
{
    if (!pn)
        return NULL;
    for (size_t i = 0; i < g_cam131.size(); i++)
        if (g_cam131[i].pn == pn)
            return &g_cam131[i];
    return NULL;
}

// tell everybody "this view is mine now" -- PunEvent.OwnershipUpdate, whose
// payload is int[]{viewId, ownerActorNr} (PhotonNetwork.OwnershipUpdate)
static void _Cam131Broadcast(int viewId, int actor)
{
    if (!PhotonNetwork_RaiseEventInternal || !RaiseEventOptions_Default || !SendOptions_SendReliable)
        return;
    if (viewId <= 0 || actor <= 0)
        return;

    if (!g_sendOpts131)
        return;

    Il2CppArraySize* pair = (Il2CppArraySize*)API::il2cpp_array_new(Int32, 2);
    if (!pair)
        return;
    ((int32_t*)pair->vector)[0] = viewId;
    ((int32_t*)pair->vector)[1] = actor;

    Il2CppObject* opts = NULL;
    API::il2cpp_field_static_get_value(RaiseEventOptions_Default, &opts);
    if (!opts)
        return;
    *(uint8_t*)((uintptr_t)opts + OFF_RaiseEventOptions_CachingOption) = 0; // EventCaching.DoNotCache
    *(uint8_t*)((uintptr_t)opts + OFF_RaiseEventOptions_Receivers) = 0;    // ReceiverGroup.Others
    *(Il2CppObject**)((uintptr_t)opts + OFF_RaiseEventOptions_TargetActors) = NULL;

    SendOptions so;
    API::il2cpp_field_static_get_value(SendOptions_SendReliable, &so);
    Il2CppObject* soBoxed = API::il2cpp_value_box(g_sendOpts131, &so);
    uint8_t codeByte131 = 212;
    Il2CppObject* code = API::il2cpp_value_box(Byte, &codeByte131);

    invoke<Il2CppObject*>(PhotonNetwork_RaiseEventInternal, NULL, code, (Il2CppObject*)pair, opts, soBoxed);
    LOGI("[Cam131] ownership broadcast view=%d -> actor=%d", viewId, actor);
}

static void _Cam131Apply(uintptr_t pv, int actor, bool mine)
{
    if (!pv)
        return;
    *(int*)(pv + OFF_PhotonView_OwnerActorNr) = actor;
    *(bool*)(pv + OFF_PhotonView_IsMine) = mine;
    *(bool*)(pv + OFF_PhotonView_AmOwner) = mine;
    if (mine && g_cam131LocalPlayerObj)
        *(uintptr_t*)(pv + OFF_PhotonView_Owner) = g_cam131LocalPlayerObj;
}

static void _Cam131Release(Cam131Slot& s)
{
    if (!s.pv || !s.claimed)
        return;
    _Cam131Apply(s.pv, s.origOwner, false);
    if (Menu.Game.bCamForce131)
        _Cam131Broadcast(*(int*)(s.pv + OFF_PhotonView_ViewId), s.origOwner);
    s.claimed = false;
    LOGI("[Cam131] released view=%d back to actor=%d", *(int*)(s.pv + OFF_PhotonView_ViewId), s.origOwner);
}

// =====================================================================
// [cam137] Break Players: targeting + friends list
// =====================================================================
struct Bt137Entry
{
    uintptr_t setup;
    int actor;
    bool selected;
};
static std::vector<Bt137Entry> g_bt137;
static std::vector<std::string> g_friends137;
static bool g_friendsLoaded137 = false;
static const char* kFriendsCfg137 =
    "/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook/friends.cfg";

static void _Bt137Load137()
{
    if (g_friendsLoaded137)
        return;
    g_friendsLoaded137 = true;
    FILE* f = fopen(kFriendsCfg137, "r");
    if (!f)
        return;
    char buf[160];
    while (fgets(buf, sizeof(buf), f))
    {
        std::string s(buf);
        while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' '))
            s.pop_back();
        if (!s.empty())
            g_friends137.push_back(s);
    }
    fclose(f);
    LOGI("[Break137] friends loaded: %d", (int)g_friends137.size());
}

static void _Bt137Save137()
{
    mkdir("/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook", 0775);
    FILE* f = fopen(kFriendsCfg137, "w");
    if (!f)
        return;
    for (size_t i = 0; i < g_friends137.size(); i++)
        fprintf(f, "%s\n", g_friends137[i].c_str());
    fclose(f);
}

static bool _Bt137IsFriend137(const std::string& nick)
{
    if (nick.empty())
        return false;
    for (size_t i = 0; i < g_friends137.size(); i++)
        if (g_friends137[i] == nick)
            return true;
    return false;
}

static uintptr_t _Bt137Owner137(uintptr_t setup)
{
    uintptr_t pn = setup ? *(uintptr_t*)(setup + OFF_BlPlayerSetup_PlayerNetwork) : 0;
    uintptr_t pv = pn ? *(uintptr_t*)(pn + OFF_PlayerNetwork_PhotonView) : 0;
    return pv ? *(uintptr_t*)(pv + OFF_PhotonView_Owner) : 0;
}

static int _Bt137Actor137(uintptr_t setup)
{
    uintptr_t owner = _Bt137Owner137(setup);
    return owner ? *(int*)(owner + OFF_PhotonPlayer_ActorNumber) : 0;
}

static std::string _Bt137Nick137(uintptr_t setup)
{
    uintptr_t owner = _Bt137Owner137(setup);
    if (!owner)
        return std::string();
    Il2CppString* nick = *(Il2CppString**)(owner + OFF_PhotonPlayer_NickName);
    if (!nick)
        return std::string();
    return to_string(nick);
}

static Bt137Entry* _Bt137Touch137(uintptr_t setup)
{
    _Bt137Load137();
    if (!setup)
        return NULL;
    for (size_t i = 0; i < g_bt137.size(); i++)
    {
        if (g_bt137[i].setup == setup)
        {
            g_bt137[i].actor = _Bt137Actor137(setup);
            return &g_bt137[i];
        }
    }
    Bt137Entry e;
    e.setup = setup;
    e.actor = _Bt137Actor137(setup);
    e.selected = true; // new players are targeted by default
    g_bt137.push_back(e);
    return &g_bt137.back();
}

// drop entries whose player object is gone
static void _Bt137Prune137()
{
    for (size_t i = 0; i < g_bt137.size();)
    {
        bool alive = false;
        for (size_t j = 0; j < s_PlayersList.size(); j++)
            if (s_PlayersList[j] == g_bt137[i].setup) { alive = true; break; }
        if (!alive)
            g_bt137.erase(g_bt137.begin() + i);
        else
            i++;
    }
}

// [cam145] the local player is NEVER a target: none of the Break Players /
// Server Lag effects may apply to me, only to others.
static int _MyActor146()
{
    if (!PhotonNetwork_get_LocalPlayer)
        return 0;
    Il2CppObject *lp146 = invoke<Il2CppObject *>(PhotonNetwork_get_LocalPlayer, NULL);
    if (!lp146)
        return 0;
    int a146 = *(int *)((uintptr_t)lp146 + OFF_PhotonPlayer_ActorNumber);
    return a146 > 0 ? a146 : 0;
}

// [cam146] "is this me?" by actor number only. The old version asked the
// Player.IsLocal field through the owner pointer and, when that read came back
// odd, filtered out EVERY player - which is why Break Players went dead.
// Now: unknown players stay targets (fail-open; a wrong extra target is better
// than a dead feature).
static bool _IsMe145(uintptr_t setup)
{
    if (!setup)
        return true;
    if (setup == s_PlayerNetworkLocalPlayer)
        return true;
    int me146 = _MyActor146();
    int actor146 = _Bt137Actor137(setup);
    if (me146 > 0 && actor146 > 0)
        return actor146 == me146;
    return false;
}

static bool _Bt137ShouldBreak137(uintptr_t setup)
{
    if (_IsMe145(setup))
        return false;
    if (Menu.Game.bBreakAllPlayers)
        return true;
    Bt137Entry* e = _Bt137Touch137(setup);
    return e && e->selected;
}

static void _Bt137DrawTargets137()
{
    _Bt137Prune137();
    ImGui::TextDisabled("Targets:");
    if (g_bt137.empty())
        ImGui::TextDisabled("  (no other players)");
    for (size_t i = 0; i < g_bt137.size(); i++)
    {
        std::string nick = _Bt137Nick137(g_bt137[i].setup);
        char fallback[48];
        if (nick.empty())
        {
            snprintf(fallback, sizeof(fallback), "player %d", g_bt137[i].actor);
            nick = fallback;
        }
        bool isFriend = false; // [cam141] friends list removed
        char label[192];
        snprintf(label, sizeof(label), "%s##bt137_%d", nick.c_str(), (int)i);
        if (isFriend)
        {
            ImGui::TextDisabled("  %s (friend)", nick.c_str());
            continue;
        }
        ImGui::Checkbox(label, &g_bt137[i].selected);
    }
}

static void _Bt137DrawFriends137()
{
    _Bt137Load137();
    _Bt137Prune137();
    ImGui::TextDisabled("Players in room (press + to protect, - to unprotect):");
    if (g_bt137.empty())
        ImGui::TextDisabled("  (no other players)");
    for (size_t i = 0; i < g_bt137.size(); i++)
    {
        std::string nick = _Bt137Nick137(g_bt137[i].setup);
        char fallback[48];
        if (nick.empty())
        {
            snprintf(fallback, sizeof(fallback), "player %d", g_bt137[i].actor);
            nick = fallback;
        }
        bool isFriend = false; // [cam141] friends list removed
        char btn[128];
        snprintf(btn, sizeof(btn), "%s##fr137_%d", isFriend ? "-" : "+", (int)i);
        if (ImGui::Button(btn))
        {
            if (isFriend)
            {
                for (size_t k = 0; k < g_friends137.size(); k++)
                    if (g_friends137[k] == nick) { g_friends137.erase(g_friends137.begin() + k); break; }
            }
            else
            {
                g_friends137.push_back(nick);
            }
            _Bt137Save137();
        }
        ImGui::SameLine();
        ImGui::TextUnformatted(nick.c_str());
        if (isFriend)
        {
            ImGui::SameLine();
            ImGui::TextDisabled("(friend)");
        }
    }
    if (!g_friends137.empty())
    {
        ImGui::Separator();
        ImGui::TextDisabled("Friends:");
        for (size_t i = 0; i < g_friends137.size(); i++)
            ImGui::BulletText("%s", g_friends137[i].c_str());
    }
}

// [cam138] fat targeted event: a malformed RPC-range event full of ints, sent
// only to the target actor. Their PUN parses it as an RPC payload -> heavy work /
// error spam on their side (gamble: may disconnect or kick you, so it is opt-in).
static void _Bt138Lag(int actor)
{
    if (actor <= 0)
        return;
    if (!PhotonNetwork_RaiseEventInternal || !RaiseEventOptions_Default || !SendOptions_SendReliable || !g_sendOpts131)
        return;
    static Il2CppArraySize* s_payload138 = NULL;
    if (!s_payload138)
        s_payload138 = (Il2CppArraySize*)API::il2cpp_array_new(Int32, 4096);
    if (!s_payload138)
        return;

    Il2CppArraySize* tgt138 = (Il2CppArraySize*)API::il2cpp_array_new(Int32, 1);
    if (!tgt138)
        return;
    ((int32_t*)tgt138->vector)[0] = actor;

    Il2CppObject* opts138 = NULL;
    API::il2cpp_field_static_get_value(RaiseEventOptions_Default, &opts138);
    if (!opts138)
        return;
    *(uint8_t*)((uintptr_t)opts138 + OFF_RaiseEventOptions_CachingOption) = 0;      // DoNotCache
    *(uint8_t*)((uintptr_t)opts138 + OFF_RaiseEventOptions_Receivers) = 0;          // Others
    *(Il2CppObject**)((uintptr_t)opts138 + OFF_RaiseEventOptions_TargetActors) = (Il2CppObject*)tgt138;

    SendOptions so138;
    API::il2cpp_field_static_get_value(SendOptions_SendReliable, &so138);
    Il2CppObject* soBoxed138 = API::il2cpp_value_box(g_sendOpts131, &so138);
    uint8_t code138 = 200; // PunEvent.RPC with a non-Hashtable payload
    Il2CppObject* codeO138 = API::il2cpp_value_box(Byte, &code138);
    invoke<Il2CppObject*>(PhotonNetwork_RaiseEventInternal, NULL, codeO138, (Il2CppObject*)s_payload138, opts138, soBoxed138);
}

// [cam138] "props per spawn": repeat the game's own spawn call with a grid of
// offsets. Spawn Hack gate + slider; reentry-guarded because we call the original.
void (*bl_SpawnObject138)(uintptr_t, int16_t, Vector3, Quaternion, bool, uintptr_t, bool);
static bool g_spawn138Busy = false;
void _bl_SpawnObject138(uintptr_t inst, int16_t id138, Vector3 pos138, Quaternion rot138, bool a3138, uintptr_t dict138, bool a5138)
{
    if (bl_SpawnObject138)
        bl_SpawnObject138(inst, id138, pos138, rot138, a3138, dict138, a5138);

    if (g_spawn138Busy || !bl_SpawnObject138)
        return;
    if (!Menu.Game.bSpawnHack || Menu.Game.iSpawnCount138 <= 1)
        return;

    g_spawn138Busy = true;
    int n138 = Menu.Game.iSpawnCount138;
    if (n138 > 20) n138 = 20;
    for (int k = 1; k < n138; k++)
    {
        Vector3 p138 = pos138;
        p138.X += 0.7f * (float)(k % 4);
        p138.Z += 0.7f * (float)(k / 4);
        bl_SpawnObject138(inst, id138, p138, rot138, a3138, dict138, a5138);
    }
    g_spawn138Busy = false;
}

// [cam139] Server Lag: networked object spam. Prefab names are read from the
// game's own catalog (same walker the pets feature uses), then PhotonNetwork.
// Instantiate is called near every player in the room - i.e. the objects really
// appear on everyone's screen, not just mine. Optional chase mode drags the
// spawned objects toward the nearest player, pigs/NPC loop keeps spawning.
static std::vector<std::string> s_names139;
static std::vector<uintptr_t> s_spam139;
static int s_seq139 = 0;

static bool _PtrOk139(uintptr_t go)
{
    if (go < 0x100000000ULL || go > 0x800000000000ULL) return false;
    uintptr_t klass = *(uintptr_t*)go;
    if (!libaddress || klass < (uintptr_t)libaddress || klass > (uintptr_t)libaddress + 0x8000000ULL) return false;
    return true;
}

// [cam140] s_ok139 / s_total139 are declared early (the menu reads them)

static void _Spam139AddName139(const std::string &nm139)
{
    if (nm139.empty() || nm139.size() > 96) return;
    if (std::find(s_names139.begin(), s_names139.end(), nm139) != s_names139.end()) return;
    s_names139.push_back(nm139);
}

// [cam140] Prefab-name discovery. Three independent sources, then every
// candidate is verified with Resources.Load - only names that really resolve are
// used for PhotonNetwork.Instantiate, so we can no longer spawn nothing (or
// throw) because of bogus catalog strings.
static void _Spam139RefreshNames()
{
    s_names139.clear();
    s_ok139.clear();
    if (!libaddress) return;

    // --- source 1: pets. The Pet tab spawns these through the very same
    // PhotonNetwork.Instantiate call, so these names are proven good.
    _PetRefreshList107();
    for (size_t i139 = 0; i139 < s_petNames107.size(); i139++)
        _Spam139AddName139(s_petNames107[i139]);
    size_t pets139 = s_names139.size();

    // --- source 2: walk every catalog (props / vehicles / player / others)
    if (Type_GetType && Type_GetType->methodPointer && Resources_FindObjectsOfTypeAll && Resources_FindObjectsOfTypeAll->methodPointer)
    {
        Il2CppObject *t1647 = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)((Il2CppObject *)API::il2cpp_string_new("Class1647, Assembly-CSharp"), NULL);
        Il2CppObject *arrObj = t1647 ? ((Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer)(t1647, NULL) : NULL;
        Il2CppArraySize *arr = (Il2CppArraySize *)arrObj;
        if (arr && arr->max_length > 0 && arr->max_length <= 64)
        {
            Il2CppObject **vec = (Il2CppObject **)arr->vector;
            for (size_t i139 = 0; i139 < arr->max_length; i139++)
            {
                uintptr_t inst139 = (uintptr_t)vec[i139];
                if (!inst139) continue;
                uintptr_t allCat139 = *(uintptr_t *)(inst139 + 0xB8);
                if (!allCat139) continue;
                const int listOffs139[4] = {0x20, 0x28, 0x30, 0x38};
                for (int li = 0; li < 4; li++)
                {
                    Il2CppObject **cats139 = NULL; int catCount139 = 0;
                    if (!_PetList107(*(uintptr_t *)(allCat139 + listOffs139[li]), &cats139, &catCount139)) continue;
                    for (int ci = 0; ci < catCount139; ci++)
                    {
                        uintptr_t cat139 = (uintptr_t)cats139[ci];
                        if (!cat139) continue;
                        Il2CppObject **items139 = NULL; int itemCount139 = 0;
                        if (!_PetList107(*(uintptr_t *)(cat139 + 0x38), &items139, &itemCount139)) continue;
                        for (int ii = 0; ii < itemCount139 && s_names139.size() < 600; ii++)
                        {
                            uintptr_t item139 = (uintptr_t)items139[ii];
                            if (!item139) continue;
                            _Spam139AddName139(_PetReadStr107(*(Il2CppString **)(item139 + 0x40)));
                            _Spam139AddName139(_PetReadStr107(*(Il2CppString **)(item139 + 0x10)));
                        }
                    }
                }
            }
        }
    }
    size_t cats139 = s_names139.size();

    // --- verify with Resources.Load (null == prefab does not exist)
    if (Resources_Load && Resources_Load->methodPointer)
    {
        for (size_t i139 = 0; i139 < s_names139.size() && i139 < 700; i139++)
        {
            Il2CppObject *o139 = ((Il2CppObject *(*)(Il2CppString *, void *))Resources_Load->methodPointer)(
                API::il2cpp_string_new(s_names139[i139].c_str()), NULL);
            if (o139) s_ok139.push_back(s_names139[i139]);
        }
    }
    s_total139 = s_names139.size();
    LOGI("[Lag140] names: pets=%zu catalog-total=%zu verified=%zu", pets139, cats139, s_ok139.size());
    if (s_ok139.empty())
        LOGI("[Lag140] NOTHING verified - spawning disabled (report this line)");
}

static const char *_Spam139PickName()
{
    static std::string s_pig139;
    if (Menu.Game.bLagPigs139)
    {
        if (s_pig139.empty())
        {
            const std::vector<std::string> &pp139 = s_ok139.empty() ? s_names139 : s_ok139; // [cam140]
            for (auto &nm139 : pp139)
            {
                std::string low139;
                for (char c139 : nm139) low139 += (char)tolower((unsigned char)c139);
                if (low139.find("pig") != std::string::npos || low139.find("npc") != std::string::npos ||
                    low139.find("animal") != std::string::npos)
                { s_pig139 = nm139; break; }
            }
            if (s_pig139.empty() && !pp139.empty()) s_pig139 = pp139[0]; // [cam140]
            LOGI("[Lag139] pig/NPC prefab='%s'", s_pig139.c_str());
        }
        if (!s_pig139.empty()) return s_pig139.c_str();
    }
    static uint32_t s_rng139 = 0x9E3779B9u;
    s_rng139 ^= s_rng139 << 13; s_rng139 ^= s_rng139 >> 17; s_rng139 ^= s_rng139 << 5;
    const std::vector<std::string> &pool139 = s_ok139.empty() ? s_names139 : s_ok139; // [cam140]
    if (pool139.empty()) return NULL;
    return pool139[s_rng139 % pool139.size()].c_str();
}

static bool _Spam139Spawn(const char *name139, Vector3 pos139)
{
    if (!name139 || !PhotonNetwork_Instantiate || !PhotonNetwork_Instantiate->methodPointer) return false;
    if (s_spam139.size() >= 1500) return false; // hard cap: never crash ourselves
    Quaternion rot139 = {0.0f, 0.0f, 0.0f, 1.0f};
    float ang139 = (float)(++s_seq139) * 0.9f;
    pos139.X += cosf(ang139) * 2.0f;
    pos139.Z += sinf(ang139) * 2.0f;
    pos139.Y += 0.6f;
    Il2CppObject *go139 = ((Il2CppObject *(*)(Il2CppString *, Vector3, Quaternion, uint8_t, Il2CppObject *, void *))(PhotonNetwork_Instantiate->methodPointer))(
        API::il2cpp_string_new(name139), pos139, rot139, (uint8_t)1, NULL, NULL);
    if (!go139) return false;
    s_spam139.push_back((uintptr_t)go139);
    return true;
}

static Vector3 _Spam139PosOf(uintptr_t pn139)
{
    Vector3 v139 = {0.0f, 0.0f, 0.0f};
    if (!pn139 || !Component_get_transform || !Component_get_transform->methodPointer ||
        !Transform_get_position || !Transform_get_position->methodPointer) return v139;
    uintptr_t tr139 = ((uintptr_t (*)(uintptr_t, void *))Component_get_transform->methodPointer)(pn139, NULL);
    if (!tr139) return v139;
    return ((Vector3 (*)(uintptr_t, void *))Transform_get_position->methodPointer)(tr139, NULL);
}

static Vector3 _Spam144FrontOf(uintptr_t pn144, float dist144) // [cam144]
{
    Vector3 p144 = _Spam139PosOf(pn144);
    if (!libaddress || !pn144 || !Component_get_transform || !Component_get_transform->methodPointer)
        return p144;
    uintptr_t tr144 = ((uintptr_t (*)(uintptr_t, void *))Component_get_transform->methodPointer)(pn144, NULL);
    if (!tr144)
        return p144;
    Vector3 fwd144 = ((Vector3 (*)(uintptr_t))(libaddress + RVA_Transform_get_forward))(tr144);
    p144.X += fwd144.X * dist144;
    p144.Z += fwd144.Z * dist144;
    p144.Y += 0.4f;
    return p144;
}

static bool _Spawn147ById(int16_t id, Vector3 pos, Quaternion rot); // [cam147] fwd
static void _Ids148Refresh();                                        // [cam148] fwd
static bool _Spawn147Npc(int16_t id, Vector3 pos, Quaternion rot);  // [cam147] fwd

static void _Spam139Burst()
{
    if (s_ids147.empty() && s_npcIds147.empty()) _Ids148Refresh();           // [cam148] harvest ids
    int per139 = 3;                                                          // [cam144]

    // [cam147] preferred path: spawn ids the game itself used
    if (!s_ids147.empty() || !s_npcIds147.empty())
    {
        int spawned147 = 0;
        auto one147 = [&](Vector3 pos144) {
            for (int k147 = 0; k147 < per139; k147++)
            {
                bool npc147 = !s_npcIds147.empty() && (((k147 + g_spam146Total) % 4) == 3);
                if (npc147)
                    spawned147 += _Spawn147Npc(s_npcIds147[(size_t)(rand() % s_npcIds147.size())], pos144, Quaternion{0, 0, 0, 1}) ? 1 : 0;
                else if (!s_ids147.empty())
                    spawned147 += _Spawn147ById(s_ids147[(size_t)(rand() % s_ids147.size())], pos144, Quaternion{0, 0, 0, 1}) ? 1 : 0;
            }
        };
        for (uintptr_t setup144 : s_PlayersList)
        {
            if (_IsMe145(setup144)) continue;
            uintptr_t pn144 = *(uintptr_t *)(setup144 + OFF_BlPlayerSetup_PlayerNetwork);
            if (!pn144) continue;
            one147(_Spam144FrontOf(pn144, 2.5f));
        }
        if (Menu.Game.bLagAtMe146 && s_PlayerNetworkLocalPlayer)
            one147(_Spam144FrontOf(s_PlayerNetworkLocalPlayer, 2.5f));
        g_spam146Last = spawned147;
        g_spam146Total += spawned147;
        if (spawned147) LOGI("[Lag150] burst spawned=%d props=%zu npc=%zu master=%d", spawned147, s_ids147.size(), s_npcIds147.size(),
                             libaddress ? (int)((bool (*)(void))(libaddress + RVA_PhotonNetwork_IsMasterClient))() : -1);
        else LOGI("[Lag147] burst(id) nothing: no players? players=%zu", s_PlayersList.size());
        return;
    }

    if (s_ok139.empty())
    {
        LOGI("[Lag148] no ids: catalogs=%zu props-in-world=? (press refresh ids)", s_ids147.size());
        return;
    }
    if (per139 < 1) per139 = 1;
    if (per139 > 10) per139 = 10;
    int spawned139 = 0;
    for (uintptr_t setup139 : s_PlayersList) // [cam144] random props in front of every OTHER player
    {
        if (_IsMe145(setup139)) continue; // [cam145] not in front of me
        uintptr_t pn139 = *(uintptr_t *)(setup139 + OFF_BlPlayerSetup_PlayerNetwork);
        if (!pn139) continue;
        Vector3 p139 = _Spam144FrontOf(pn139, 2.5f);
        for (int k139 = 0; k139 < per139; k139++)
            if (_Spam139Spawn(_Spam139PickName(), p139)) spawned139++;
    }
    if (Menu.Game.bLagAtMe146 && s_PlayerNetworkLocalPlayer) // [cam146] opt-in solo/test spawn
    {
        Vector3 p146 = _Spam144FrontOf(s_PlayerNetworkLocalPlayer, 2.5f);
        for (int k146 = 0; k146 < per139; k146++)
            if (_Spam139Spawn(_Spam139PickName(), p146)) spawned139++;
    }
    g_spam146Last = spawned139;  // [cam146]
    g_spam146Total += spawned139;
    static int s_burstLog139 = 0;
    if (s_burstLog139 < 12) { s_burstLog139++; LOGI("[Lag140] burst spawned=%d total=%zu pool=%zu", spawned139, s_spam139.size(), s_ok139.size()); }
}

static void _Spam139Cleanup()
{
    if (!libaddress) return;
    auto destroy139 = (void (*)(Il2CppObject *, void *))(libaddress + RVA_PhotonNetwork_DestroyGO139);
    size_t n139 = 0;
    for (uintptr_t go139 : s_spam139)
    {
        if (!_PtrOk139(go139)) continue;
        destroy139((Il2CppObject *)go139, NULL);
        n139++;
    }
    LOGI("[Lag139] cleanup destroyed=%zu of %zu", n139, s_spam139.size());
    s_spam139.clear();
}

static void _Spam139Chase()
{
    if (s_spam139.empty()) return;
    if (!Component_get_transform || !Component_get_transform->methodPointer ||
        !Transform_get_position || !Transform_get_position->methodPointer ||
        !Transform_set_position || !Transform_set_position->methodPointer) return;
    std::vector<Vector3> ppos139;
    for (uintptr_t setup139 : s_PlayersList)
    {
        if (_IsMe145(setup139)) continue; // [cam145] never chase me
        uintptr_t pn139 = *(uintptr_t *)(setup139 + OFF_BlPlayerSetup_PlayerNetwork);
        if (!pn139) continue;
        Vector3 v139 = _Spam139PosOf(pn139);
        if (v139.X == 0.0f && v139.Y == 0.0f && v139.Z == 0.0f) continue;
        ppos139.push_back(v139);
    }
    if (ppos139.empty()) return;
    int moved139 = 0;
    for (size_t i139 = 0; i139 < s_spam139.size(); )
    {
        uintptr_t go139 = s_spam139[i139];
        if (!_PtrOk139(go139)) { s_spam139.erase(s_spam139.begin() + i139); continue; }
        uintptr_t tr139 = ((uintptr_t (*)(uintptr_t, void *))Component_get_transform->methodPointer)(go139, NULL);
        if (!tr139) { s_spam139.erase(s_spam139.begin() + i139); continue; }
        Vector3 p139 = ((Vector3 (*)(uintptr_t, void *))Transform_get_position->methodPointer)(tr139, NULL);
        size_t best139 = 0; float bd139 = 1e30f;
        for (size_t k139 = 0; k139 < ppos139.size(); k139++)
        {
            float dx139 = ppos139[k139].X - p139.X, dy139 = ppos139[k139].Y - p139.Y, dz139 = ppos139[k139].Z - p139.Z;
            float d139 = dx139 * dx139 + dy139 * dy139 + dz139 * dz139;
            if (d139 < bd139) { bd139 = d139; best139 = k139; }
        }
        Vector3 t139 = ppos139[best139];
        float dx139 = t139.X - p139.X, dy139 = t139.Y - p139.Y, dz139 = t139.Z - p139.Z;
        float len139 = sqrtf(dx139 * dx139 + dy139 * dy139 + dz139 * dz139);
        if (len139 > 1.0f)
        {
            float s139 = 0.30f / len139;
            p139.X += dx139 * s139; p139.Y += dy139 * s139; p139.Z += dz139 * s139;
            ((void (*)(uintptr_t, Vector3))(Transform_set_position->methodPointer))(tr139, p139);
        }
        i139++; moved139++;
        if (moved139 > 500) break; // per-frame budget
    }
}

// [cam147] Server Lag, real path. bl_BuildManager owns the authoritative spawn:
//   get_Instance()                                 0x21C4950
//   SpawnObjectMasterClient(short id, pos, rot,...) 0x21C7AC0
// We hook the spawn calls the game itself makes when you place a build item, so
// the mod LEARNS the valid spawn ids instead of guessing prefab names
// (Resources.Load on prefab names returned nothing at all on 1.9.66).
// [cam147] s_ids147 / s_npcIds147 are declared early (premium page reads them)

static void _LearnId147(std::vector<int16_t> &dst, int16_t id, const char *what)
{
    if (id <= 0)
        return;
    if (std::find(dst.begin(), dst.end(), id) != dst.end())
        return;
    if (dst.size() >= 96)
        return;
    dst.push_back(id);
    LOGI("[Lag147] learned %s id=%d (total %zu)", what, (int)id, dst.size());
}

void (*bm_SpawnMC147)(uintptr_t, int16_t, Vector3, Quaternion, bool, Il2CppArraySize *);
void _bm_SpawnMC147(uintptr_t inst, int16_t id, Vector3 pos, Quaternion rot, bool a3, Il2CppArraySize *arr)
{
    if (bm_SpawnMC147)
        bm_SpawnMC147(inst, id, pos, rot, a3, arr);
    _LearnId147(s_ids147, id, "prop");
}

void (*bm_SpawnNPC147)(uintptr_t, int, int16_t, Vector3, Quaternion, bool);
void _bm_SpawnNPC147(uintptr_t inst, int actor, int16_t id, Vector3 pos, Quaternion rot, bool a4)
{
    if (bm_SpawnNPC147)
        bm_SpawnNPC147(inst, actor, id, pos, rot, a4);
    _LearnId147(s_npcIds147, id, "npc");
}

static bool _Spawn147ById(int16_t id, Vector3 pos, Quaternion rot)
{
    if (!libaddress || id <= 0)
        return false;
    // [cam150] SpawnObjectMasterClient only works on the MASTER client; if we are
    // a guest, spawn the same prefab through PhotonNetwork.Instantiate using the
    // name the game's own cache reports for that id.
    bool master150 = ((bool (*)(void))(libaddress + RVA_PhotonNetwork_IsMasterClient))();
    if (!master150 && Menu.Game.bAutoMaster150)
    {
        // [cam150] SpawnObjectMasterClient is authoritative-only. The mod can take
        // the host role (same primitive as Steal Host), then the real spawn works.
        static auto s_lastMC150 = std::chrono::steady_clock::now();
        auto nowMC150 = std::chrono::steady_clock::now();
        if (std::chrono::duration<float>(nowMC150 - s_lastMC150).count() >= 5.0f && PhotonNetwork_get_LocalPlayer)
        {
            s_lastMC150 = nowMC150;
            Il2CppObject *lp150 = invoke<Il2CppObject *>(PhotonNetwork_get_LocalPlayer, NULL);
            if (lp150)
            {
                auto setMC150 = (void (*)(Il2CppObject *, void *))(libaddress + RVA_PhotonNetwork_SetMasterClient);
                setMC150(lp150, NULL);
                LOGI("[Lag150] not master -> requested master client");
            }
        }
    }
    if (!master150)
    {
        auto it150 = s_name150.find(id);
        if (it150 == s_name150.end() || it150->second.empty())
            return false;
        if (!PhotonNetwork_Instantiate || !PhotonNetwork_Instantiate->methodPointer)
            return false;
        Il2CppObject *go150 = ((Il2CppObject *(*)(Il2CppString *, Vector3, Quaternion, uint8_t, Il2CppObject *, void *))(PhotonNetwork_Instantiate->methodPointer))(
            API::il2cpp_string_new(it150->second.c_str()), pos, rot, (uint8_t)1, NULL, NULL);
        return go150 != NULL;
    }
    uintptr_t bm147 = ((uintptr_t (*)(void))(libaddress + RVA_BuildManager_GetInstance147))();
    if (!bm147)
        return false;
    auto fn147 = (void (*)(uintptr_t, int16_t, Vector3, Quaternion, bool, Il2CppArraySize *))(libaddress + RVA_BuildManager_SpawnObjectMC147);
    Il2CppArraySize *empty147 = (Il2CppArraySize *)API::il2cpp_array_new(Object_class, 0);
    fn147(bm147, id, pos, rot, false, empty147);
    return true;
}

static bool _Spawn147Npc(int16_t id, Vector3 pos, Quaternion rot)
{
    if (!libaddress || id <= 0)
        return false;
    if (!((bool (*)(void))(libaddress + RVA_PhotonNetwork_IsMasterClient))()) // [cam150]
    {
        _Spawn147ById(id, pos, rot); // triggers the master-client request path
        return false;
    }
    uintptr_t bm147 = ((uintptr_t (*)(void))(libaddress + RVA_BuildManager_GetInstance147))();
    if (!bm147)
        return false;
    auto fn147 = (void (*)(uintptr_t, int, int16_t, Vector3, Quaternion, bool))(libaddress + RVA_BuildManager_SpawnNPC147);
    fn147(bm147, _MyActor146(), id, pos, rot, false);
    return true;
}

// [cam148] Where the real ids come from (verified in the dump):
//   Class908 (catalog item)  : public short field_0x20  -> spawn id
//                              field_0x10 / field_0x40   -> names
//   Class1846 (spawned prop) : public short field_0x38  -> its spawn id
//   bl_AllCatalogData        : m_PropsCatalogs @0x20, m_Vehicles @0x28,
//                              m_Player @0x30, m_Others @0x38
// So we no longer touch prefab names at all: ids are read straight out of the
// catalogs and out of the props that already exist in the room.
static void _Ids148Add(std::vector<int16_t> &dst, int id)
{
    if (id <= 0 || id > 32767) return;
    int16_t v = (int16_t)id;
    if (std::find(dst.begin(), dst.end(), v) != dst.end()) return;
    if (dst.size() >= 600) return;
    dst.push_back(v);
}

static bool _Ids148Has(const std::string &hay, const char *needle)
{
    return hay.find(needle) != std::string::npos;
}

// [cam151] Custom server creation through the game's own UI object:
//   bl_CreateGame.Awake()                   0x232E578  -> we cache the instance
//   bl_CreateGame+0x100 inputField_NameServer
//   bl_CreateGame+0x118 inputField_PasswrodCreate
//   bl_CreateGame.CreateRoom()              0x232ED88  -> the real create action
//   PhotonNetwork.ConnectToRegion("ru")     0x3C2E2C4  -> force RU
// Going through CreateRoom() (instead of PhotonNetwork.CreateRoom directly) keeps
// every room property the server browser expects (mode, map, players, props).
void (*cg_Awake151)(uintptr_t, void *);
void _cg_Awake151(uintptr_t inst, void *mi)
{
    g_createGame151 = inst;
    if (cg_Awake151)
        cg_Awake151(inst, mi);
}

static void _SetInputText151(uintptr_t input, const char *text)
{
    if (!input || !text || !API::il2cpp_runtime_invoke)
        return;
    static const MethodInfo *m151 = NULL;
    if (!m151)
    {
        Il2CppDomain *d151 = API::il2cpp_domain_get ? (Il2CppDomain *)API::il2cpp_domain_get() : NULL;
        Il2CppClass *k151 = d151 ? lib::il2cpp_find_class(d151, "UnityEngine.UI", "InputField") : NULL;
        if (k151)
            m151 = lib::il2cpp_find_method(k151, "set_text", 1);
    }
    if (!m151)
        return;
    Il2CppString *str151 = API::il2cpp_string_new(text);
    void *prm151[1] = {&str151};
    API::il2cpp_runtime_invoke(m151, (Il2CppObject *)input, prm151, NULL);
}

static void _CreateRoom151()
{
    if (!libaddress)
        return;
    if (!g_createGame151)
    {
        LOGI("[Room151] bl_CreateGame not captured yet - open Play (create game) screen once");
        return;
    }
    uintptr_t inName151 = *(uintptr_t *)(g_createGame151 + 0x100);
    _SetInputText151(inName151, g_roomName151);

    uintptr_t inPass151 = *(uintptr_t *)(g_createGame151 + 0x118);
    if (inPass151 && g_roomPass151[0])
        _SetInputText151(inPass151, g_roomPass151);

    if (g_forceRu151)
    {
        auto region151 = (bool (*)(Il2CppString *, void *))(libaddress + RVA_Photon_ConnectToRegion151);
        region151(API::il2cpp_string_new("ru"), NULL);
        LOGI("[Room151] region -> ru");
    }
    ((void (*)(uintptr_t, void *))(libaddress + RVA_CreateGame_CreateRoom151))(g_createGame151, NULL);
    LOGI("[Room151] create requested: name='%s' pass=%d ru=%d", g_roomName151, g_roomPass151[0] ? 1 : 0, g_forceRu151 ? 1 : 0);
}

static bool _PhIsConn152() { return libaddress ? ((bool (*)(void *))(libaddress + RVA_Photon_IsConnected152))(NULL) : false; }
static bool _PhInRoom152() { return libaddress ? ((bool (*)(void *))(libaddress + RVA_Photon_InRoom152))(NULL) : false; }
static void _PhDisc152() { if (libaddress) ((void (*)(void *))(libaddress + RVA_Photon_Disconnect152))(NULL); }
static bool _PhLeave152(bool inactive) { return libaddress ? ((bool (*)(bool, void *))(libaddress + RVA_Photon_LeaveRoom152))(inactive, NULL) : false; }

static void _Q152Step(const char *msg)
{
    snprintf(g_q152Msg152, sizeof(g_q152Msg152), "%s", msg ? msg : "");
    g_q152Stamp = std::chrono::steady_clock::now();
}

static float _Q152Age()
{
    return std::chrono::duration<float>(std::chrono::steady_clock::now() - g_q152Stamp).count();
}

static void _SetSliderValue152(uintptr_t slider, float v)
{
    if (!slider || !API::il2cpp_runtime_invoke)
        return;
    static const MethodInfo *m152 = NULL;
    if (!m152)
    {
        Il2CppDomain *d = API::il2cpp_domain_get ? (Il2CppDomain *)API::il2cpp_domain_get() : NULL;
        Il2CppClass *k = d ? lib::il2cpp_find_class(d, "UnityEngine.UI", "Slider") : NULL;
        if (k)
            m152 = lib::il2cpp_find_method(k, "set_value", 1);
    }
    if (!m152)
        return;
    void *prm[1] = {&v};
    API::il2cpp_runtime_invoke(m152, (Il2CppObject *)slider, prm, NULL);
}

static bool _OctoCreateOne152()
{
    if (!libaddress || !g_createGame151)
    {
        _Q152Step("open Play (create game) screen once");
        return false;
    }
    uintptr_t inName = *(uintptr_t *)(g_createGame151 + 0x100);
    if (inName)
        _SetInputText151(inName, kRoomName152);
    uintptr_t inPass = *(uintptr_t *)(g_createGame151 + 0x118);
    if (inPass)
        _SetInputText151(inPass, kRoomPass152);
    ((void (*)(uintptr_t, Il2CppString *, void *))(libaddress + RVA_CG_SaveName152))(g_createGame151, API::il2cpp_string_new(kRoomName152), NULL);
    uintptr_t slider = *(uintptr_t *)(g_createGame151 + 0x180);
    if (slider)
        _SetSliderValue152(slider, 1.0f);
    ((void (*)(uintptr_t, float, void *))(libaddress + RVA_CG_PlayerCount152))(g_createGame151, 1.0f, NULL);
    ((void (*)(uintptr_t, void *))(libaddress + RVA_CreateGame_CreateRoom151))(g_createGame151, NULL);
    g_q152Made++;
    LOGI("[Tool152] create room #1 name=%s pass=%s players=1", kRoomName152, kRoomPass152);
    return true;
}

// [cam153] multi-room host: room #1 comes from the game's own create flow,
// rooms #2..N are separate Photon LoadBalancingClient instances living in our
// own thread (each one keeps its own connection, so every room stays alive).

static const uintptr_t RVA_LBC_CTOR153 = 0x3C03A38;      // LoadBalancingClient(ConnectionProtocol)
static const uintptr_t RVA_LBC_SET_APPID153 = 0x3C03128;
static const uintptr_t RVA_LBC_SET_VER153 = 0x3C03118;
static const uintptr_t RVA_LBC_SET_AUTH153 = 0x3C03148;
static const uintptr_t RVA_LBC_CONNREG153 = 0x3C04DA4;   // ConnectToRegionMaster(string)
static const uintptr_t RVA_LBC_SERVICE153 = 0x3C05FB4;
static const uintptr_t RVA_LBC_OPCREATE153 = 0x3C0692C;  // OpCreateRoom(EnterRoomParams)
static const uintptr_t RVA_LBC_OPLEAVE153 = 0x3C06D60;   // OpLeaveRoom(bool,bool)
static const uintptr_t RVA_LBC_DISC153 = 0x3C003C8;
static const uintptr_t RVA_LBC_INROOM153 = 0x3C039A4;
static const uintptr_t RVA_LBC_STATE153 = 0x3C03358;
static const uintptr_t RVA_AUTH_CTOR153 = 0x3C13EE0;     // AuthenticationValues(string token)
static const uintptr_t RVA_AUTH_TOKEN153 = 0x3C13EC0;
static const uintptr_t RVA_AUTH_GETUID153 = 0x3C13ED0;
static const uintptr_t RVA_AUTH_SETUID153 = 0x3C13ED8;
static const uintptr_t RVA_AUTH_GETTYPE153 = 0x3C13E90;
static const uintptr_t RVA_AUTH_SETTYPE153 = 0x3C13E98;
static const uintptr_t RVA_AUTH_GETPARAMS153 = 0x3C13EA0;
static const uintptr_t RVA_AUTH_SETPARAMS153 = 0x3C13EA8;
static const uintptr_t RVA_AUTH_SETTOK153 = 0x3C13EB8;
static const uintptr_t RVA_ERP_CTOR153 = 0x3C06780;      // EnterRoomParams()
static const uintptr_t RVA_RO_CTOR153 = 0x3C110DC;       // RoomOptions()
static const uintptr_t RVA_PN_CREATEROOM153 = 0x3C30154; // PhotonNetwork.CreateRoom(name,opts,lobby,expected)

static bool (*g_origCreateRoom153)(Il2CppString *, Il2CppObject *, Il2CppObject *, Il2CppObject *, void *);
static bool _HookCreateRoom153(Il2CppString *name, Il2CppObject *opts, Il2CppObject *lobby, Il2CppObject *expected, void *mi)
{
    if (opts)
    {
        g_tplOpts153 = opts;
        g_tplLobby153 = lobby;
        g_tplGot153 = true;
        LOGI("[Bot153] room template captured name=%s", name ? to_string(name).c_str() : "?");
    }
    return g_origCreateRoom153 ? g_origCreateRoom153(name, opts, lobby, expected, mi) : false;
}

static bool _BotsInit153()
{
    if (kLBC153)
        return true;
    Il2CppDomain *d153 = API::il2cpp_domain_get ? (Il2CppDomain *)API::il2cpp_domain_get() : NULL;
    if (!d153)
        return false;
    kLBC153 = lib::il2cpp_find_class(d153, "Photon.Realtime", "LoadBalancingClient");
    kAuth153 = lib::il2cpp_find_class(d153, "Photon.Realtime", "AuthenticationValues");
    kERP153 = lib::il2cpp_find_class(d153, "Photon.Realtime", "EnterRoomParams");
    kRO153 = lib::il2cpp_find_class(d153, "Photon.Realtime", "RoomOptions");
    kPN153 = lib::il2cpp_find_class(d153, "Photon.Pun", "PhotonNetwork");
    kHT153 = lib::il2cpp_find_class(d153, "ExitGames.Client.Photon", "Hashtable");
    kStr153 = lib::il2cpp_find_class(d153, "System", "String");
    if (!kLBC153 || !kAuth153 || !kERP153 || !kRO153 || !kPN153)
    {
        LOGI("[Bot153] class lookup failed lbc=%p auth=%p erp=%p ro=%p pn=%p",
             (void *)kLBC153, (void *)kAuth153, (void *)kERP153, (void *)kRO153, (void *)kPN153);
        kLBC153 = NULL;
        return false;
    }
    return true;
}

static std::string _BotName153(int i)
{
    std::string s153 = kRoomName152;
    for (int k153 = 0; k153 < i; k153++)
        s153 += "\xE2\x80\x8B"; // zero-width space: room names must be unique, look identical
    return s153;
}

static Il2CppObject *_GameAppSettings153()
{
    if (!kPN153)
        return NULL;
    const MethodInfo *m153 = lib::il2cpp_find_method(kPN153, "get_PhotonServerSettings", 0);
    Il2CppObject *ss153 = invoke<Il2CppObject *>(m153, NULL);
    if (!ss153)
        return NULL;
    return *(Il2CppObject **)((uintptr_t)ss153 + 0x18); // ServerSettings.AppSettings
}

static Il2CppObject *_CloneAuth153()
{
    if (!kPN153 || !kAuth153)
        return NULL;
    const MethodInfo *m153 = lib::il2cpp_find_method(kPN153, "get_AuthValues", 0);
    Il2CppObject *src153 = invoke<Il2CppObject *>(m153, NULL);
    if (!src153)
        return NULL;

    Il2CppString *params153 = ((Il2CppString *(*)(Il2CppObject *, void *))(libaddress + RVA_AUTH_GETPARAMS153))(src153, NULL);
    Il2CppString *tok153 = ((Il2CppString *(*)(Il2CppObject *, void *))(libaddress + RVA_AUTH_TOKEN153))(src153, NULL);
    Il2CppString *uid153 = ((Il2CppString *(*)(Il2CppObject *, void *))(libaddress + RVA_AUTH_GETUID153))(src153, NULL);

    if ((!params153 || to_string(params153).empty()) && (!tok153 || to_string(tok153).empty()))
    {
        LOGI("[Bot153] game auth is empty (log in first)");
        return NULL;
    }

    Il2CppObject *dst153 = API::il2cpp_object_new(kAuth153);
    if (!dst153)
        return NULL;
    ((void (*)(Il2CppObject *, void *))(libaddress + RVA_AUTH_CTOR153))(dst153, NULL);
    unsigned char at153 = ((unsigned char (*)(Il2CppObject *, void *))(libaddress + RVA_AUTH_GETTYPE153))(src153, NULL);
    ((void (*)(Il2CppObject *, unsigned char, void *))(libaddress + RVA_AUTH_SETTYPE153))(dst153, at153, NULL);
    if (params153)
        ((void (*)(Il2CppObject *, Il2CppString *, void *))(libaddress + RVA_AUTH_SETPARAMS153))(dst153, params153, NULL);
    if (uid153)
        ((void (*)(Il2CppObject *, Il2CppString *, void *))(libaddress + RVA_AUTH_SETUID153))(dst153, uid153, NULL);
    if (tok153)
        ((void (*)(Il2CppObject *, Il2CppString *, void *))(libaddress + RVA_AUTH_SETTOK153))(dst153, tok153, NULL);

    LOGI("[Bot153] auth clone type=%d params=%s user=%s",
         (int)at153,
         params153 ? to_string(params153).c_str() : "-",
         uid153 ? to_string(uid153).c_str() : "-");
    return dst153;
}

static Il2CppObject *_BotNew153(const char *region, int idx)
{
    Il2CppObject *bot153 = API::il2cpp_object_new(kLBC153);
    if (!bot153)
        return NULL;
    ((void (*)(Il2CppObject *, int, void *))(libaddress + RVA_LBC_CTOR153))(bot153, 0, NULL); // ConnectionProtocol.Udp

    Il2CppObject *as153 = _GameAppSettings153();
    if (as153)
    {
        Il2CppString *appId153 = *(Il2CppString **)((uintptr_t)as153 + 0x10);
        Il2CppString *appVer153 = *(Il2CppString **)((uintptr_t)as153 + OFF_AppSettings_AppVersion);
        if (appId153)
            ((void (*)(Il2CppObject *, Il2CppString *, void *))(libaddress + RVA_LBC_SET_APPID153))(bot153, appId153, NULL);
        if (appVer153)
            ((void (*)(Il2CppObject *, Il2CppString *, void *))(libaddress + RVA_LBC_SET_VER153))(bot153, appVer153, NULL);
        LOGI("[Bot153] bot %d appId=%s ver=%s", idx + 1,
             appId153 ? to_string(appId153).c_str() : "?", appVer153 ? to_string(appVer153).c_str() : "?");
    }
    else
        LOGI("[Bot153] bot %d no PhotonServerSettings", idx + 1);

    Il2CppObject *av153 = _CloneAuth153();
    if (av153)
        ((void (*)(Il2CppObject *, Il2CppObject *, void *))(libaddress + RVA_LBC_SET_AUTH153))(bot153, av153, NULL);

    Il2CppString *reg153 = API::il2cpp_string_new(region);
    bool ok153 = ((bool (*)(Il2CppObject *, Il2CppString *, void *))(libaddress + RVA_LBC_CONNREG153))(bot153, reg153, NULL);
    LOGI("[Bot153] bot %d ConnectToRegionMaster(%s) = %d", idx + 1, region, ok153 ? 1 : 0);
    return bot153;
}

static Il2CppObject *_BotsOpts153()
{
    if (g_tplOpts153)
        return g_tplOpts153;
    if (g_defOpts153)
        return g_defOpts153;
    if (!kRO153 || !kHT153 || !kStr153)
        return NULL;

    Il2CppObject *ro153 = API::il2cpp_object_new(kRO153);
    if (!ro153)
        return NULL;
    ((void (*)(Il2CppObject *, void *))(libaddress + RVA_RO_CTOR153))(ro153, NULL);
    *(int *)((uintptr_t)ro153 + 0x14) = 1;
    *(int *)((uintptr_t)ro153 + 0x18) = 0;
    *(int *)((uintptr_t)ro153 + 0x1C) = 0;

    uint8_t one153 = 1;
    void *p153[1] = {&one153};
    const char *setters153[] = {"set_IsVisible", "set_IsOpen", "set_CleanupCacheOnLeave", "set_PublishUserId"};
    for (int i153 = 0; i153 < 4; i153++)
    {
        const MethodInfo *m153 = lib::il2cpp_find_method(kRO153, setters153[i153], 1);
        if (m153)
            API::il2cpp_runtime_invoke(m153, ro153, p153, NULL);
    }

    Il2CppObject *ht153 = API::il2cpp_object_new(kHT153);
    if (ht153)
    {
        const MethodInfo *mc153 = lib::il2cpp_find_method(kHT153, ".ctor", 0);
        if (mc153)
            API::il2cpp_runtime_invoke(mc153, ht153, NULL, NULL);
        invoke<Il2CppObject *>(Hashtable_set_Item, ht153, API::il2cpp_string_new("password"), API::il2cpp_string_new(kRoomPass152));
        *(Il2CppObject **)((uintptr_t)ro153 + 0x28) = ht153;
    }

    Il2CppArraySize *keys153 = (Il2CppArraySize *)API::il2cpp_array_new(kStr153, 1);
    if (keys153)
    {
        ((Il2CppString **)keys153->vector)[0] = API::il2cpp_string_new("password");
        *(Il2CppObject **)((uintptr_t)ro153 + 0x30) = keys153;
    }

    g_defOpts153 = ro153;
    LOGI("[Bot153] default room options built (max=1, password=%s)", kRoomPass152);
    return ro153;
}

static bool _BotCreate153(Il2CppObject *bot153, int idx)
{
    Il2CppObject *opts153 = _BotsOpts153();
    if (!opts153 || !kERP153)
        return false;
    Il2CppObject *erp153 = API::il2cpp_object_new(kERP153);
    if (!erp153)
        return false;
    ((void (*)(Il2CppObject *, void *))(libaddress + RVA_ERP_CTOR153))(erp153, NULL);
    std::string nm153 = _BotName153(idx + 1);
    *(Il2CppString **)((uintptr_t)erp153 + 0x10) = API::il2cpp_string_new(nm153.c_str());
    *(Il2CppObject **)((uintptr_t)erp153 + 0x18) = opts153;
    if (g_tplOpts153)
        *(Il2CppObject **)((uintptr_t)erp153 + 0x20) = g_tplLobby153;
    *(int *)((uintptr_t)opts153 + 0x14) = 1;
    return ((bool (*)(Il2CppObject *, Il2CppObject *, void *))(libaddress + RVA_LBC_OPCREATE153))(bot153, erp153, NULL);
}

static void _BotsKill153()
{
    g_bots153Run = false;
    if (g_bots153Thread.joinable())
        g_bots153Thread.join();
    for (int i153 = 0; i153 < g_bots153N; i153++)
    {
        Il2CppObject *b153 = g_bots153[i153];
        if (!b153)
            continue;
        ((bool (*)(Il2CppObject *, bool, bool, void *))(libaddress + RVA_LBC_OPLEAVE153))(b153, false, false, NULL);
        ((void (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_DISC153))(b153, NULL);
        g_bots153[i153] = NULL;
        g_bots153State[i153] = 0;
        g_bots153Tick[i153] = 0;
    }
    g_bots153N = 0;
    g_bots153Ok = 0;
    LOGI("[Bot153] all bots stopped");
}

static void _BotsRun153()
{
    if (API::il2cpp_thread_attach && API::il2cpp_domain_get)
        API::il2cpp_thread_attach((Il2CppDomain *)API::il2cpp_domain_get());
    while (g_bots153Run)
    {
        for (int i153 = 0; i153 < g_bots153N; i153++)
        {
            Il2CppObject *b153 = g_bots153[i153];
            if (!b153)
                continue;
            ((void (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_SERVICE153))(b153, NULL);

            if (g_bots153State[i153] == 1)
            {
                if (++g_bots153Tick[i153] >= 70) // ~3.5s after connect
                {
                    bool ok153 = _BotCreate153(b153, i153);
                    if (ok153)
                    {
                        g_bots153State[i153] = 2;
                        g_bots153Tick[i153] = 0;
                        LOGI("[Bot153] bot %d OpCreateRoom ok", i153 + 1);
                    }
                    else
                    {
                        g_bots153Tick[i153] = 40;
                        LOGI("[Bot153] bot %d OpCreateRoom retry state=%d", i153 + 1,
                             (int)((int (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_STATE153))(b153, NULL));
                    }
                }
            }
            else if (g_bots153State[i153] == 2)
            {
                if (((bool (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_INROOM153))(b153, NULL))
                {
                    g_bots153State[i153] = 3;
                    g_bots153Ok++;
                    LOGI("[Bot153] bot %d is HOSTING, live rooms=%d (+1 real)", i153 + 1, g_bots153Ok);
                }
                else if (++g_bots153Tick[i153] > 240)
                {
                    g_bots153State[i153] = 4;
                    LOGI("[Bot153] bot %d create timeout state=%d", i153 + 1,
                         (int)((int (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_STATE153))(b153, NULL));
                }
            }
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(50));
    }
}

static void _BotsSpawn153(int count, const char *region)
{
    if (!libaddress || count <= 0)
        return;
    if (!_BotsInit153())
    {
        LOGI("[Bot153] init failed");
        return;
    }
    _BotsKill153();
    if (!_BotsOpts153())
    {
        snprintf(g_q152Msg152, sizeof(g_q152Msg152), "room options failed (see log)");
        LOGI("[Bot153] no room options, cannot spawn");
        return;
    }
    g_bots153N = count > kBotMax153 ? kBotMax153 : count;
    for (int i153 = 0; i153 < g_bots153N; i153++)
    {
        g_bots153[i153] = _BotNew153(region, i153);
        g_bots153State[i153] = g_bots153[i153] ? 1 : 4;
        g_bots153Tick[i153] = 0;
    }
    g_bots153Run = true;
    g_bots153Thread = std::thread(_BotsRun153);
    LOGI("[Bot153] spawned %d extra hosts on region %s", g_bots153N, region);
}

static void _OctoTool152Stop()
{
    _BotsKill153();
    g_q152State = 0;
    _Q152Step("stopped");
    LOGI("[Tool152] stopped");
}

static void _OctoTool152Start()
{
    if (!libaddress)
        return;
    _BotsKill153();
    if (!_BotsInit153())
    {
        snprintf(g_q152Msg152, sizeof(g_q152Msg152), "host init failed (see log)");
        LOGI("[Tool152] host init failed");
        return;
    }
    int n153 = g_srvCount152 < 1 ? 1 : (g_srvCount152 > 10 ? 10 : g_srvCount152);
    g_q152Max = n153;
    g_q152Made = 0;
    g_q152State = 0;
    const char *reg153 = kRegions152[g_regionIdx152];
    g_curRegion152 = reg153;
    LOGI("[Tool152] start: %d servers on %s, name/pass %s - no game flow needed", n153, reg153, kRoomName152);
    _BotsSpawn153(n153, reg153);
}

static void _OctoTool152Tick()
{
    // [cam154] everything runs in the bot thread
}

// [cam155] hide every lobby room from the browser for everyone:
//   read the lobby list the game already receives (bl_MainMenuUI.OnRoomListUpdate),
//   join each room with a raw Photon client, then push game-property 254 (isVisible)
//   and 253 (isOpen) = false through LoadBalancingClient.OpSetPropertiesOfRoom.
static const uintptr_t RVA_LBC_OPJOIN155 = 0x3C06B18;      // OpJoinRoom(EnterRoomParams)
static const uintptr_t RVA_LBC_OPSETROOM155 = 0x3C07BA8;   // OpSetPropertiesOfRoom(Hashtable,Hashtable,WebFlags)

static void _Rooms155Capture(List *roomList)
{
    if (!roomList || !roomList->items || !roomList->items->vector)
        return;
    std::vector<std::string> names;
    uintptr_t *vec = (uintptr_t *)roomList->items->vector;
    for (size_t i = 0; i < roomList->size; i++)
    {
        uintptr_t info = vec[i];
        if (!info)
            continue;
        Il2CppString *nm = *(Il2CppString **)(info + 0x40); // RoomInfo.name
        if (nm)
            names.push_back(to_string(nm));
    }
    std::lock_guard<std::mutex> lk(g_rooms155Mx);
    g_rooms155.swap(names);
}

static bool _HideJoin155(Il2CppObject *bot, const std::string &name)
{
    for (int attempt = 0; attempt < 3 && g_hide155Run; attempt++)
    {
        Il2CppObject *erp = API::il2cpp_object_new(kERP153);
        if (!erp)
            return false;
        ((void (*)(Il2CppObject *, void *))(libaddress + RVA_ERP_CTOR153))(erp, NULL);
        *(Il2CppString **)((uintptr_t)erp + 0x10) = API::il2cpp_string_new(name.c_str());
        bool r = ((bool (*)(Il2CppObject *, Il2CppObject *, void *))(libaddress + RVA_LBC_OPJOIN155))(bot, erp, NULL);
        if (!r)
        {
            std::this_thread::sleep_for(std::chrono::milliseconds(400));
            continue;
        }
        for (int w = 0; w < 40 && g_hide155Run; w++)
        {
            if (((bool (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_INROOM153))(bot, NULL))
                return true;
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
        }
    }
    return false;
}

static bool _HideProps155(Il2CppObject *bot)
{
    static Il2CppClass *kByte155 = NULL;
    if (!kByte155)
    {
        Il2CppDomain *d = API::il2cpp_domain_get ? (Il2CppDomain *)API::il2cpp_domain_get() : NULL;
        kByte155 = d ? lib::il2cpp_find_class(d, "System", "Byte") : NULL;
    }
    if (!kByte155 || !kHT153 || !API::il2cpp_value_box)
        return false;

    Il2CppObject *ht = API::il2cpp_object_new(kHT153);
    if (!ht)
        return false;
    const MethodInfo *mc = lib::il2cpp_find_method(kHT153, ".ctor", 0);
    if (mc)
        API::il2cpp_runtime_invoke(mc, ht, NULL, NULL);

    uint8_t zero = 0, k254 = 254, k253 = 253;
    Il2CppObject *boxedZero = API::il2cpp_value_box(kByte155, &zero);
    Il2CppObject *keyVis = API::il2cpp_value_box(kByte155, &k254);
    Il2CppObject *keyOpen = API::il2cpp_value_box(kByte155, &k253);
    invoke<Il2CppObject *>(Hashtable_set_Item, ht, keyVis, boxedZero);
    invoke<Il2CppObject *>(Hashtable_set_Item, ht, keyOpen, boxedZero);

    return ((bool (*)(Il2CppObject *, Il2CppObject *, Il2CppObject *, Il2CppObject *, void *))(libaddress + RVA_LBC_OPSETROOM155))(bot, ht, NULL, NULL, NULL);
}

static void _HideThread155()
{
    if (API::il2cpp_thread_attach && API::il2cpp_domain_get)
        API::il2cpp_thread_attach((Il2CppDomain *)API::il2cpp_domain_get());
    if (!_BotsInit153())
    {
        snprintf(g_hide155Msg, sizeof(g_hide155Msg), "init failed (see log)");
        g_hide155Run = false;
        return;
    }

    std::vector<std::string> names;
    {
        std::lock_guard<std::mutex> lk(g_rooms155Mx);
        names = g_rooms155;
    }
    if (names.empty())
    {
        snprintf(g_hide155Msg, sizeof(g_hide155Msg), "room list is empty - open the browser first");
        g_hide155Run = false;
        return;
    }

    const char *region155 = (g_curRegion152 && g_curRegion152[0]) ? g_curRegion152 : kRegions152[g_regionIdx152];
    Il2CppObject *bot = _BotNew153(region155, 0);
    if (!bot)
    {
        snprintf(g_hide155Msg, sizeof(g_hide155Msg), "host client failed");
        g_hide155Run = false;
        return;
    }

    LOGI("[Hide155] cleaning %d rooms on %s", (int)names.size(), region155);
    for (size_t i = 0; i < names.size() && g_hide155Run; i++)
    {
        bool ok = _HideJoin155(bot, names[i]);
        if (ok)
        {
            bool hidden = _HideProps155(bot);
            ((bool (*)(Il2CppObject *, bool, bool, void *))(libaddress + RVA_LBC_OPLEAVE153))(bot, false, false, NULL);
            if (hidden)
                g_hide155Done++;
            else
                g_hide155Fail++;
            LOGI("[Hide155] '%s' joined, hidden=%d", names[i].c_str(), hidden ? 1 : 0);
        }
        else
        {
            g_hide155Fail++;
            LOGI("[Hide155] '%s' join failed (full/locked/removed)", names[i].c_str());
        }
        snprintf(g_hide155Msg, sizeof(g_hide155Msg), "%d hidden, %d failed of %d",
                 g_hide155Done, g_hide155Fail, (int)names.size());
        std::this_thread::sleep_for(std::chrono::milliseconds(200));
    }

    ((void (*)(Il2CppObject *, void *))(libaddress + RVA_LBC_DISC153))(bot, NULL);
    g_hide155Run = false;
    LOGI("[Hide155] done: %d hidden / %d failed", g_hide155Done, g_hide155Fail);
}

static void _HideStart155()
{
    if (!libaddress || g_hide155Run)
        return;
    g_hide155Done = 0;
    g_hide155Fail = 0;
    g_hide155Run = true;
    snprintf(g_hide155Msg, sizeof(g_hide155Msg), "starting");
    if (g_hide155Thread.joinable())
        g_hide155Thread.join();
    g_hide155Thread = std::thread(_HideThread155);
    LOGI("[Hide155] start");
}

static void _HideStop155()
{
    g_hide155Run = false;
    if (g_hide155Thread.joinable())
        g_hide155Thread.join();
    snprintf(g_hide155Msg, sizeof(g_hide155Msg), "stopped");
    LOGI("[Hide155] stopped");
}

// [cam149] THE id source (from the dump):
//   Photon.Pun.CashePhotonObjects (ScriptableObject, it is bl_BuildManager+0x78)
//     ResourceCache       : Dictionary<short, CasheOject> @0x18
//     ResourceCacheString : Dictionary<string, CasheOject> @0x20
//     CasheOject { GameObject Prefab @0x10; string nameID @0x18; short numberID @0x20; }
//     short GetByteByName(string)   /   string GetByIndex(short)
// So we just ask the game: GetByIndex(id) != null  =>  id is a real spawnable.
// No Type lookups, no prefab names, no guessing.
static void _Ids149Refresh()
{
    if (!libaddress || !API::il2cpp_runtime_invoke)
        return;
    static Il2CppClass *s_kls149 = NULL;
    static const MethodInfo *s_getIdx149 = NULL;
    if (!s_kls149)
    {
        Il2CppDomain *dom149 = API::il2cpp_domain_get ? (Il2CppDomain *)API::il2cpp_domain_get() : NULL;
        s_kls149 = dom149 ? lib::il2cpp_find_class(dom149, "Photon.Pun", "CashePhotonObjects") : NULL;
        if (!s_kls149 && dom149) // some builds keep it in the root namespace
            s_kls149 = lib::il2cpp_find_class(dom149, "", "CashePhotonObjects");
        if (s_kls149)
            s_getIdx149 = lib::il2cpp_find_method(s_kls149, "GetByIndex", 1);
    }
    uintptr_t bm149 = ((uintptr_t (*)(void))(libaddress + RVA_BuildManager_GetInstance147))();
    uintptr_t cache149 = bm149 ? *(uintptr_t *)(bm149 + 0x78) : 0;
    LOGI("[Lag149] bm=%p cache=%p kls=%p getByIndex=%p", (void *)bm149, (void *)cache149, (void *)s_kls149, (void *)s_getIdx149);
    if (!cache149 || !s_getIdx149)
        return;

    size_t before149 = s_ids147.size();
    int found149 = 0;
    for (int id149 = 1; id149 <= 1600; id149++)
    {
        int16_t sid149 = (int16_t)id149;
        void *prm149[1] = {&sid149};
        Il2CppString *nm149 = (Il2CppString *)API::il2cpp_runtime_invoke(s_getIdx149, (Il2CppObject *)cache149, prm149, NULL);
        if (!nm149)
            continue;
        std::string name149 = to_string(nm149);
        if (name149.empty())
            continue;
        found149++;
        std::string low149;
        for (char c149 : name149) low149 += (char)tolower((unsigned char)c149);
        bool npc149 = false; // [cam150] wider match (names may be localised)
        const char *npcWords149[] = {"pig", "npc", "animal", "mob", "bot", "zombie", "zomb",
                                     "свин", "хрюш", "живот", "зомби", "пет", "pet"};
        for (const char *w149 : npcWords149)
            if (low149.find(w149) != std::string::npos) { npc149 = true; break; }
        s_name150[(int16_t)id149] = name149;
        _Ids148Add(npc149 ? s_npcIds147 : s_ids147, id149);
        if (found149 <= 12)
            LOGI("[Lag149] id=%d name=%s (npc=%d)", id149, name149.c_str(), npc149 ? 1 : 0);
    }
    LOGI("[Lag149] cache ids=%d props=%zu npc=%zu (+%zu)", found149, s_ids147.size(), s_npcIds147.size(), s_ids147.size() - before149);
}

static void _Ids148Refresh()
{
    _Ids149Refresh(); // [cam149] primary: ask the game's own id cache
    if (!s_ids147.empty() || !s_npcIds147.empty())
        return;
    if (!libaddress || !Type_GetType || !Type_GetType->methodPointer ||
        !Resources_FindObjectsOfTypeAll || !Resources_FindObjectsOfTypeAll->methodPointer)
        return;
    size_t before = s_ids147.size();
    size_t beforeNpc = s_npcIds147.size();

    Il2CppObject *(*findType)(Il2CppObject *, void *) =
        (Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer;
    Il2CppObject *(*findAll)(Il2CppObject *, void *) =
        (Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer;

    // --- 1. props that already exist in the world carry their id in Class1846+0x38
    Il2CppObject *tObj148 = findType((Il2CppObject *)API::il2cpp_string_new("Class1846, Assembly-CSharp"), NULL);
    Il2CppArraySize *arrObj148 = tObj148 ? (Il2CppArraySize *)findAll(tObj148, NULL) : NULL;
    if (arrObj148 && arrObj148->max_length && arrObj148->max_length < 20000)
    {
        Il2CppObject **vec148 = (Il2CppObject **)arrObj148->vector;
        for (size_t i148 = 0; i148 < arrObj148->max_length; i148++)
        {
            uintptr_t o148 = (uintptr_t)vec148[i148];
            if (!o148) continue;
            _Ids148Add(s_ids147, (int)*(int16_t *)(o148 + 0x38));
        }
    }

    // --- 2. the catalogs themselves
    Il2CppObject *tCat148 = findType((Il2CppObject *)API::il2cpp_string_new("bl_AllCatalogData, Assembly-CSharp"), NULL);
    Il2CppArraySize *arrCat148 = tCat148 ? (Il2CppArraySize *)findAll(tCat148, NULL) : NULL;
    int cats148 = 0, items148 = 0;
    if (arrCat148 && arrCat148->max_length && arrCat148->max_length <= 64)
    {
        Il2CppObject **vecCat148 = (Il2CppObject **)arrCat148->vector;
        const int listOffs148[4] = {0x20, 0x28, 0x30, 0x38};
        for (size_t i148 = 0; i148 < arrCat148->max_length; i148++)
        {
            uintptr_t allCat148 = (uintptr_t)vecCat148[i148];
            if (!allCat148) continue;
            for (int li148 = 0; li148 < 4; li148++)
            {
                Il2CppObject **lists148 = NULL; int catCount148 = 0;
                if (!_PetList107(*(uintptr_t *)(allCat148 + listOffs148[li148]), &lists148, &catCount148)) continue;
                for (int ci148 = 0; ci148 < catCount148; ci148++)
                {
                    uintptr_t cat148 = (uintptr_t)lists148[ci148];
                    if (!cat148) continue;
                    cats148++;
                    std::string catName148 = _PetReadStr107(*(Il2CppString **)(cat148 + 0x18));
                    std::string low148;
                    for (char c148 : catName148) low148 += (char)tolower((unsigned char)c148);
                    bool npcCat148 = _Ids148Has(low148, "npc") || _Ids148Has(low148, "pig") ||
                                     _Ids148Has(low148, "animal") || _Ids148Has(low148, "mob") ||
                                     _Ids148Has(low148, "живот") || _Ids148Has(low148, "свин");
                    Il2CppObject **items148 = NULL; int itemCount148 = 0;
                    if (!_PetList107(*(uintptr_t *)(cat148 + 0x38), &items148, &itemCount148)) continue;
                    for (int ii148 = 0; ii148 < itemCount148; ii148++)
                    {
                        uintptr_t item148 = (uintptr_t)items148[ii148];
                        if (!item148) continue;
                        int id148 = (int)*(int16_t *)(item148 + 0x20); // Class908.field_0x20 (short id)
                        if (id148 <= 0) continue;
                        items148 = items148; // keep
                        _Ids148Add(npcCat148 ? s_npcIds147 : s_ids147, id148);
                        items148 = items148;
                    }
                }
            }
        }
    }

    LOGI("[Lag148] ids=%zu(+%zu) npcIds=%zu(+%zu) catalogs=%d",
         s_ids147.size(), s_ids147.size() - before, s_npcIds147.size(), s_npcIds147.size() - beforeNpc, cats148);
}

// [cam144] Break Players: destroy every Photon object owned by a target.
// Views are enumerated once per pass; Destroy(PhotonView) is the networked call
// the game itself uses, so the objects disappear for everybody.
static void _DestroyTheir144Tick()
{
    if (!Menu.Game.bDestroyTheir144 || !libaddress || !Type_GetType || !Type_GetType->methodPointer ||
        !Resources_FindObjectsOfTypeAll || !Resources_FindObjectsOfTypeAll->methodPointer)
        return;
    static auto s_last144 = std::chrono::steady_clock::now();
    auto now144 = std::chrono::steady_clock::now();
    if (std::chrono::duration<float>(now144 - s_last144).count() < 2.0f) return;
    s_last144 = now144;

    // who are we allowed to touch?
    std::vector<int> actors144;
    for (uintptr_t setup144 : s_PlayersList)
    {
        if (!setup144) continue;
        if (!_Bt137ShouldBreak137(setup144)) continue;
        int a144 = _Bt137Actor137(setup144);
        if (a144 > 0) actors144.push_back(a144);
    }
    if (actors144.empty()) return;

    int myActor145 = -1; // [cam145] extra guard: never destroy my own objects
    if (PhotonNetwork_get_LocalPlayer)
    {
        Il2CppObject *lp145 = invoke<Il2CppObject *>(PhotonNetwork_get_LocalPlayer, NULL);
        if (lp145) myActor145 = *(int *)((uintptr_t)lp145 + OFF_PhotonPlayer_ActorNumber);
    }

    Il2CppObject *tPV144 = ((Il2CppObject *(*)(Il2CppObject *, void *))Type_GetType->methodPointer)(
        (Il2CppObject *)API::il2cpp_string_new("Photon.Pun.PhotonView, PhotonUnityNetworking"), NULL);
    if (!tPV144) return;
    Il2CppArraySize *arr144 = (Il2CppArraySize *)((Il2CppObject *(*)(Il2CppObject *, void *))Resources_FindObjectsOfTypeAll->methodPointer)(tPV144, NULL);
    if (!arr144 || !arr144->max_length) return;

    auto destroyPV144 = (void (*)(Il2CppObject *, void *))(libaddress + RVA_PhotonNetwork_DestroyPV144);
    Il2CppObject **vec144 = (Il2CppObject **)arr144->vector;
    int killed144 = 0;
    for (size_t i144 = 0; i144 < arr144->max_length && killed144 < 60; i144++)
    {
        uintptr_t pv144 = (uintptr_t)vec144[i144];
        if (!pv144) continue;
        uintptr_t owner144 = *(uintptr_t *)(pv144 + OFF_PhotonView_Owner);
        if (!owner144) continue;
        int act144 = *(int *)(owner144 + OFF_PhotonPlayer_ActorNumber);
        if (act144 == myActor145) continue; // [cam145] mine
        bool hit144 = false;
        for (size_t k144 = 0; k144 < actors144.size(); k144++)
            if (actors144[k144] == act144) { hit144 = true; break; }
        if (!hit144) continue;
        destroyPV144((Il2CppObject *)pv144, NULL);
        killed144++;
    }
    if (killed144) LOGI("[Break144] destroyed %d objects owned by targets", killed144);
}

// [cam144] Break Players: room chaos. Bounces the room host between me and the
// targets, so their lobby/room state churns and the room listing keeps flipping.
static void _RoomChaos144Tick()
{
    if (!Menu.Game.bRoomChaos144) return;
    static auto s_last144c = std::chrono::steady_clock::now();
    static bool s_flip144 = false;
    auto now144c = std::chrono::steady_clock::now();
    if (std::chrono::duration<float>(now144c - s_last144c).count() < 1.5f) return;
    s_last144c = now144c;

    // [cam145] rotate the host among the TARGETS only - my own state is left alone
    static size_t s_idx144 = 0;
    s_flip144 = !s_flip144;
    std::vector<uintptr_t> owners144;
    for (uintptr_t setup144 : s_PlayersList)
    {
        if (!setup144 || _IsMe145(setup144) || !_Bt137ShouldBreak137(setup144)) continue;
        uintptr_t owner144 = _Bt137Owner137(setup144);
        if (owner144) owners144.push_back(owner144);
    }
    if (owners144.empty()) return;
    uintptr_t target144 = owners144[s_idx144++ % owners144.size()];
    SetCurrentRoomHost(target144);
    LOGI("[Chaos144] room host -> actor %d", *(int *)(target144 + OFF_PhotonPlayer_ActorNumber));
}

static void _Spam139Tick()
{
    _DestroyTheir144Tick(); // [cam144] destroy their Photon objects
    _RoomChaos144Tick();    // [cam144] room/lobby chaos
    if (Menu.Game.bLagChase139) _Spam139Chase();
    if (!Menu.Game.bLagSpam139) return;
    static auto s_last139 = std::chrono::steady_clock::now();
    auto now139 = std::chrono::steady_clock::now();
    float interval139 = Menu.Game.fLagInterval144; // [cam144] one knob
    if (interval139 < 1.0f) interval139 = 1.0f;
    if (interval139 > 30.0f) interval139 = 30.0f;
    if (std::chrono::duration<float>(now139 - s_last139).count() < interval139) return;
    s_last139 = now139;
    _Spam139Burst();
}

static void _OctoCamHack131()
{
    if (!libaddress)
        return;

    g_cam131Frame++;

    if (!Menu.Game.bBreakPlayers)
    {
        if (!g_cam131.empty())
        {
            for (size_t i = 0; i < g_cam131.size(); i++)
                _Cam131Release(g_cam131[i]);
            g_cam131.clear();
            g_cam134.clear(); // [cam134]
        }
        g_cam131PoseOk = false;
        return;
    }

    uintptr_t local = s_PlayerNetworkLocalPlayer;
    if (!local)
        return;

    // ---- my pose: body root position + camera heading (yaw only) ----------
    uintptr_t myTr = ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(local);
    if (!myTr)
        return;
    g_cam131Pos = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(myTr);

    bool rotOk = false;
    uintptr_t cam131 = ((uintptr_t(*)(void))(libaddress + RVA_Camera_get_main))();
    uintptr_t camTr131 = cam131 ? ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(cam131) : 0;
    if (camTr131)
    {
        Vector3 fwd131 = ((Vector3(*)(uintptr_t, void*))(libaddress + RVA_Transform_get_forward))(camTr131, NULL);
        fwd131.Y = 0.0f;
        // LookRotation(forward) == yaw quaternion; zero vector would break it
        if (fwd131.X * fwd131.X + fwd131.Z * fwd131.Z > 0.0001f)
        {
            g_cam131Rot = Quaternion::LookRotation(fwd131);
            rotOk = true;
        }
    }
    if (!rotOk && g_mTpGetRot && g_mTpGetRot->methodPointer)
        g_cam131Rot = ((Quaternion(*)(uintptr_t))(g_mTpGetRot->methodPointer))(myTr);
    g_cam131PoseOk = true;

    // ---- my actor number --------------------------------------------------
    if (!g_cam131MyActor)
    {
        Il2CppObject* lp131 = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
        if (lp131)
        {
            g_cam131LocalPlayerObj = (uintptr_t)lp131;
            g_cam131MyActor = *(int*)((uintptr_t)lp131 + OFF_PhotonPlayer_ActorNumber);
        }
    }
    if (!g_cam131MyActor)
        return;

    // ---- claim every remote player's view --------------------------------

    if ((g_cam131Frame % 120) == 0)
        LOGI("[Physgun146] on actor=%d master=%d players=%d targets=%d slots=%d incoming=%d lost=%d",
             g_cam131MyActor,
             libaddress ? (int)((bool(*)(void))(libaddress + RVA_PhotonNetwork_IsMasterClient))() : -1,
             (int)s_PlayersList.size(), g_bt146Targets, (int)g_cam131.size(),
             g_cam131Incoming132, g_cam131Lost132);

    // ---- claim every remote player's view --------------------------------
    g_bt146Targets = 0; // [cam146] diagnostics
    for (size_t i = 0; i < s_PlayersList.size(); i++)
    {
        uintptr_t setup131 = s_PlayersList[i];
        if (!setup131)
            continue;

        _Bt137Touch137(setup131); // [cam137] keep the player list fresh
        if (!_Bt137ShouldBreak137(setup131))
        {
            Cam131Slot* slot137 = _Cam131Find(*(uintptr_t*)(setup131 + OFF_BlPlayerSetup_PlayerNetwork));
            if (slot137 && slot137->claimed)
                _Cam131Release(*slot137); // friend / unticked -> give it back
            continue;
        }

        g_bt146Targets++; // [cam146]

        uintptr_t pn131 = *(uintptr_t*)(setup131 + OFF_BlPlayerSetup_PlayerNetwork);
        uintptr_t pv131 = pn131 ? *(uintptr_t*)(pn131 + OFF_PlayerNetwork_PhotonView) : 0;
        if (!pv131)
            continue;

        Cam131Slot* slot131 = _Cam131Find(pn131);
        if (!slot131)
        {
            Cam131Slot ns;
            ns.setup = setup131;
            ns.pn = pn131;
            ns.pv = pv131;
            ns.origOwner = *(int*)(pv131 + OFF_PhotonView_OwnerActorNr);
            ns.claimed = false;
            ns.lastIncoming = 0;
            ns.escFrame = 0;
            ns.stage = 0;
            ns.triedMaster = false;
            g_cam131.push_back(ns);
            slot131 = &g_cam131.back();
            LOGI("[Cam131] tracked player view=%d owner=%d",
                 *(int*)(pv131 + OFF_PhotonView_ViewId), slot131->origOwner);
        }
        slot131->setup = setup131;
        slot131->pv = pv131;
        {
            uintptr_t classic134 = *(uintptr_t*)(pn131 + OFF_PlayerNetwork_TransformViewClassic); // [cam134]
            if (classic134)
                _Cam134Track(pn131, classic134);
        }

        bool mine131 = *(bool*)(pv131 + OFF_PhotonView_IsMine);
        // [cam137] optional extra: ask the game to re-run its "look" build pass
        // on the target (RPC, so ownership does not matter).
        // [cam138] break whatever else we can reach on this target
        if (Menu.Game.bBreakChat138 && (g_cam131Frame % 20) == 0 && PhotonView_RPC)
        {
            // chat is an RPC ("MessageMainInfo") - flood the room chat
            _OctoSendChatRPC115(_OctoPVOfSetup115(s_PlayerNetworkLocalPlayer), "t.me/octohookv2", 1);
        }
        if (Menu.Game.bBreakAnim138 && (g_cam131Frame % 30) == 0 && PhotonView_RPC && pv131)
        {
            auto arr138 = (Il2CppArraySize*)API::il2cpp_array_new(Object_class, 0);
            if (arr138)
            {
                PhotonView_RPC(pv131, API::il2cpp_string_new("RPCTriggerAnim"), 0, arr138);
                PhotonView_RPC(pv131, API::il2cpp_string_new("RPCFirstJoin"), 0, arr138);
            }
        }
        if (Menu.Game.bBreakLag138 && (g_cam131Frame % 15) == 0)
        {
            uintptr_t owner138 = *(uintptr_t*)(pv131 + OFF_PhotonView_Owner);
            if (owner138)
                _Bt138Lag(*(int*)(owner138 + OFF_PhotonPlayer_ActorNumber));
        }

        if (Menu.Game.bLookAtMe137 && slot131->claimed && (g_cam131Frame % 60) == 0 && PhotonView_RPC)
        {
            auto arr137 = (Il2CppArraySize*)API::il2cpp_array_new(Object_class, 2);
            if (arr137)
            {
                int lookA137 = 0, lookB137 = 0;
                ((Il2CppObject**)arr137->vector)[0] = API::il2cpp_value_box(Int32, &lookA137);
                ((Il2CppObject**)arr137->vector)[1] = API::il2cpp_value_box(Int32, &lookB137);
                PhotonView_RPC(pv131, API::il2cpp_string_new("RPCPlayerLookBuild"), 0, arr137);
            }
        }
        if (slot131->claimed)
            g_bt146Claimed++; // [cam146]
        if (!slot131->claimed)
        {
            *(uint8_t*)(pv131 + OFF_PhotonView_OwnershipTransfer) = 2; // Takeover
            _Cam131Apply(pv131, g_cam131MyActor, true);
            if (Menu.Game.bCamForce131)
            {
                _Cam131Broadcast(*(int*)(pv131 + OFF_PhotonView_ViewId), g_cam131MyActor);
                // [cam132] official path as well (PUN's own event 209/210 flow)
                if (libaddress && g_cam131LocalPlayerObj)
                    ((void (*)(uintptr_t, void *))(libaddress + RVA_PhotonView_TransferOwnership))(pv131, (void *)g_cam131LocalPlayerObj);
            }
            slot131->claimed = true;
            LOGI("[Cam131] hijacked view=%d (was actor=%d)",
                 *(int*)(pv131 + OFF_PhotonView_ViewId), slot131->origOwner);
        }
        else if (!mine131)
        {
            // [cam132] the victim (or their game code) put the ownership back
            g_cam131Lost132++;
            if ((g_cam131Frame % 60) == 0)
                LOGI("[Cam132] LOST view=%d (owner back to %d)", *(int*)(pv131 + OFF_PhotonView_ViewId), *(int*)(pv131 + OFF_PhotonView_OwnerActorNr));
        }

        if (!mine131 && (g_cam131Frame % 30) == 0)
        {
            // something reset the local flag -> claim again (OwnershipTransfer
            // is Fixed, so a legit re-take by the victim is impossible)
            _Cam131Apply(pv131, g_cam131MyActor, true);
            if (Menu.Game.bCamForce131)
                _Cam131Broadcast(*(int*)(pv131 + OFF_PhotonView_ViewId), g_cam131MyActor);
        }
    }
}

void (*bl_PlayerSetup_Start)(uintptr_t);
void _bl_PlayerSetup_Start(uintptr_t instance)
{
    bl_PlayerSetup_Start(instance);

    if (_OctoIsLocalSetup(instance))
    {
        s_PlayerNetworkLocalPlayer = instance;
        LOGI("[Fix] local player set (PlayerSetup; health cached via PlayerHealth.Awake)"); // repack52
    } else {
        s_PlayersList.push_back(instance);

    }
}

void (*bl_PlayerSetup_OnDestroy)(uintptr_t);
void _bl_PlayerSetup_OnDestroy(uintptr_t instance)
{
    if (instance)
    {
        // [repack87] pointer-identity cleanup (robust even if the local
        // flag read would now be false for a promoted local player)
        if (instance == s_PlayerNetworkLocalPlayer)
            s_PlayerNetworkLocalPlayer = 0x0;
        s_PlayersList.erase(std::remove(s_PlayersList.begin(), s_PlayersList.end(), instance), s_PlayersList.end());
    }

    bl_PlayerSetup_OnDestroy(instance);
}

void (*bl_PlayerSetup_LateUpdate)(uintptr_t);
void _bl_PlayerSetup_LateUpdate(uintptr_t instance)
{
    bl_PlayerSetup_LateUpdate(instance);
    // [repack103] keep host ability flags 1..6 forced on (bool[] @BaseManager+0x118)
    {
        static int s_tick103 = 0;
        if (++s_tick103 >= 60 && libaddress)
        {
            s_tick103 = 0;
            uintptr_t bm103 = ((uintptr_t (*)(void *))(libaddress + RVA_BaseManager_Instance))(NULL);
            if (bm103)
            {
                // [repack124] FIX Private Bypass: BaseManager+0x28 is an int enum (tool/weapon type;
                // static getter 0x2111CCC returns it as w0), NOT a room mode. Writing 3 there every tick
                // broke shooting / vehicle + aggressive NPC spawns (user report). Bypass = CanGet hooks only.
                uintptr_t arr103 = *(uintptr_t *)(bm103 + 0x118);
                if (arr103 && *(int *)(arr103 + 24) >= 7)
                {
                    uint8_t *e103 = (uint8_t *)(arr103 + 32);
                    for (int i = 0; i <= 5; i++) // [repack104] idx = flag-1 (CanBuild is idx 0!)
                    {
                        bool on103 = false;
                        switch (i) { case 0: on103 = Menu.Game.bRhBuild; break; case 1: on103 = Menu.Game.bRhVehicle; break; case 2: on103 = Menu.Game.bRhDJump; break; case 3: on103 = Menu.Game.bRhSaveMap; break; case 4: on103 = Menu.Game.bRhAttack; break; default: on103 = Menu.Game.bRhNpc; break; }
                        if (on103) e103[i] = 1;
                    }
                }
            }
            _OctoTickUnfreeze106(); // [repack106] networked unfreeze after ownership transfer
            _PetTryBindPending109(); // [repack109] bind AI targets for spawned pets
            if (_OctoUnlockArmed113()) { int found109 = _OctoUnlockRoomMenu109(); _OctoUnlockPlayerCanvas114(found109 == 0); } // [repack109][repack114] MP + local catalog unlock paths
            _OctoSpamTick115(); // [repack115] ext AutoSpamChat (rotating t.me/octohookv2)
            _OctoFovTick117(); // [repack117] camera FOV while enabled
        _OctoCamHack131(); // [cam131] hijack remote cameras (Room tab)
            _OctoPlatformTick121(); // [repack121] ext Device Spoof (Photon prop "f")
            _OctoDeviceIdTick122(); // [repack122] device id = t.me/octohookv2 (Photon prop "a")
            _OctoTool152Tick(); // [cam152] server queue
        }
    }

    // [cam140] Server Lag runs EVERY frame (was inside the 60-frame block = 1 Hz,
    // which made the rate slider do nothing). Gated to the local player setup.
    if (instance && (instance == s_PlayerNetworkLocalPlayer || _OctoIsLocalSetup(instance)))
        _Spam139Tick();

    // [repack87] lazy local promotion: Owner may be unset at Start time;
    // re-check every frame until the local player is identified.
    if (!s_PlayerNetworkLocalPlayer && _OctoIsLocalSetup(instance))
    {
        s_PlayerNetworkLocalPlayer = instance;
        s_PlayersList.erase(std::remove(s_PlayersList.begin(), s_PlayersList.end(), instance), s_PlayersList.end());
    }

    if (_OctoIsLocalSetup(instance))
    {
        // [repack92] SpinBot: the local root is NEVER rotated (camera stays put).
    // Only the angle advances here; the visible spin is produced by the
    // serialize lie in _PlayerNetwork_OnPhotonSerializeView.
    if (Menu.Game.bSpinBot)
    {
        float dtSp92 = libaddress ? ((float (*)(void))(libaddress + RVA_Time_get_deltaTime))() : 0.016f;
        if (dtSp92 <= 0.0f || dtSp92 > 0.25f) dtSp92 = 0.016f;
        g_spinAngle92 += Menu.Game.fSpinSpeed * dtSp92;
        if (g_spinAngle92 >= 360.0f) g_spinAngle92 = fmodf(g_spinAngle92, 360.0f);
    }

        _OctoFlyTick119(); // [repack125] Free Fly every frame (was 60-frame gated)
        // [repack87] InfJump on the ACTIVE controller (PlayerCharacterController
        // reached via PlayerNetwork+0x38): the old Class539.CheckGround force
        // targeted a controller that never drives the local player. PCC jump
        // gates: TankController grounded bool @+132, used-flags @+705/+707,
        // jump stage @+584 (0 = ground stage). Reset all every frame so the
        // jump button works again immediately after every jump.
        if (Menu.Game.bInfJump)
        {
            uintptr_t pnIj = *(uintptr_t*)(instance + OFF_BlPlayerSetup_PlayerNetwork);
            uintptr_t pccIj = pnIj ? *(uintptr_t*)(pnIj + 0x38) : 0;
            if (pccIj)
            {
                *(bool*)(pccIj + 132) = true;   // grounded (TankController field_0x84)
                *(bool*)(pccIj + 705) = false;  // ground jump not used
                *(bool*)(pccIj + 706) = false;  // [repack95] air jump used (was missing!)
                *(bool*)(pccIj + 707) = false;  // air jump not used
                *(bool*)(pccIj + 528) = false;  // [repack95] jump latch (was missing!)
                if (ObscuredBool_ObscuredBool) ObscuredBool_ObscuredBool(pccIj + 708, false); // [repack98] obscured jump-used gate
                *(int*)(pccIj + 584) = 0;       // jump stage -> ground stage
            }
        }



        ApplySkyColor65(); // [repack66] self-gating (own on/off + skybox restore)
    }

    if (!_OctoIsLocalSetup(instance))
    {
        uintptr_t PlayerNetwork = *(uintptr_t*)(instance + OFF_BlPlayerSetup_PlayerNetwork);
        if (PlayerNetwork)
        {
            uintptr_t CapsuleCollider = *(uintptr_t*)(PlayerNetwork + OFF_PlayerNetwork_CapsuleCollider);
            if (CapsuleCollider && Menu.enemy.radius > 0.0f)
            {
                ((void(*)(uintptr_t, float))(libaddress + RVA_CapsuleCollider_set_radius))(CapsuleCollider, 0.550000f + Menu.enemy.radius);
            }

            uintptr_t PlayerHealth = *(uintptr_t*)(PlayerNetwork + OFF_PlayerNetwork_HealthField);
            if (PlayerHealth && Menu.enemy.bAimKill)
            {
                uintptr_t Animator = *(uintptr_t*)(instance + OFF_BlPlayerSetup_Animator);
                if (!Animator)
                    return;

                uintptr_t transform = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator, 10);
                if (!transform)
                    return;

                Vector3 position = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(transform);

                ((void(*)(uintptr_t, float, Vector3, uint8_t))(libaddress + RVA_AimKill_TakeDamage))(PlayerHealth, 20.0f, position, 0);
            }
        }
    }
}

static bool (*Physics_Raycast_HitRef94)(Vector3, Vector3, void*, float, int, void*);
static bool _Physics_Raycast_HitRef94(Vector3 org94, Vector3 dir94, void* hit94, float maxDist94, int mask94, void* mi94)
{
    // [repack94] Rope Requiem: the native rope (Class734) raycasts with fixed
    // ranges (100 / 160 / 914 m). Extend range only at those exact call sites.
    if (Menu.Game.bRopeRequiem && libaddress)
    {
        uintptr_t ra94 = (uintptr_t)__builtin_return_address(0) - libaddress;
        if (ra94 == 0x2128878 || ra94 == 0x2128E30 || ra94 == 0x21291C4)
            maxDist94 = Menu.Game.fRopeRange94;
    }
    return Physics_Raycast_HitRef94(org94, dir94, hit94, maxDist94, mask94, mi94);
}
static void (*SpringJoint_set_spring94)(uintptr_t, float, void*);
static void _SpringJoint_set_spring94(uintptr_t joint94, float val94, void* mi94)
{
    // scale the spring down with range so very long shots stay controllable
    if (Menu.Game.bRopeRequiem && libaddress)
    {
        uintptr_t ra94 = (uintptr_t)__builtin_return_address(0) - libaddress;
        if (ra94 >= 0x21285D8 && ra94 < 0x2129400)
        {
            float rng94 = Menu.Game.fRopeRange94;
            if (rng94 < 1.0f) rng94 = 1.0f;
            val94 *= (100.0f / rng94);
        }
    }
    SpringJoint_set_spring94(joint94, val94, mi94);
}

void (*PlayerNetwork_OnPhotonSerializeView)(uintptr_t, uintptr_t, uintptr_t);
void _PlayerNetwork_OnPhotonSerializeView(uintptr_t instance, uintptr_t PhotonStream, uintptr_t PhotonMessageInfo)
{
    if (*(bool*)(instance + OFF_PlayerNetwork_GhostBool) && Menu.Player.bGhostMode)
    {
        if (!Menu.Player.bGhostModeChange)
        {
            return;
        }
        Menu.Player.bGhostModeChange = false;

        uintptr_t transform = ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(*(uintptr_t*)(instance + OFF_PlayerNetwork_ComponentField));

        Vector3 position = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(transform);

        float max = std::numeric_limits<float>::max();

        ((void(*)(uintptr_t, Vector3))(Transform_set_position->methodPointer))(transform, Vector3{max, max, max});

        PlayerNetwork_OnPhotonSerializeView(instance, PhotonStream, PhotonMessageInfo);

        ((void(*)(uintptr_t, Vector3))(Transform_set_position->methodPointer))(transform, position);

        return;
    }

    // [cam134] the fake pose is injected in PhotonTransformViewPositionControl /
    // RotationControl.OnPhotonSerializeView instead -- no transform is moved, so
    // held items / grabbed props no longer follow the victim to our position.

    // [repack92] SpinBot lie: yaw the synced transform ONLY while the
    // outgoing packet is being written, then restore it. The local root
    // (and therefore the camera) never actually rotates; remote clients
    // receive the spinning rotation and spin the model.
    if (Menu.Game.bSpinBot && PhotonStream && *(bool*)(PhotonStream + 0x24) /* PhotonStream.IsWriting */ && *(bool*)(instance + OFF_PlayerNetwork_GhostBool))
    {
        uintptr_t compSp92 = *(uintptr_t*)(instance + OFF_PlayerNetwork_ComponentField);
        uintptr_t trSp92 = compSp92 ? ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(compSp92) : 0;
        if (trSp92 && g_mTpGetRot && g_mTpGetRot->methodPointer && Transform_set_rotation && Transform_set_rotation->methodPointer)
        {
            Quaternion origSp92 = ((Quaternion(*)(uintptr_t))(g_mTpGetRot->methodPointer))(trSp92);
            float halfSp92 = g_spinAngle92 * 0.008726646f;
            Quaternion yawSp92(0.0f, sinf(halfSp92), 0.0f, cosf(halfSp92));
            ((void(*)(uintptr_t, Quaternion))(Transform_set_rotation->methodPointer))(trSp92, yawSp92 * origSp92);
            PlayerNetwork_OnPhotonSerializeView(instance, PhotonStream, PhotonMessageInfo);
            ((void(*)(uintptr_t, Quaternion))(Transform_set_rotation->methodPointer))(trSp92, origSp92);
            return;
        }
    }

    PlayerNetwork_OnPhotonSerializeView(instance, PhotonStream, PhotonMessageInfo);
}

void (*Application_Quit)(int);
void _Application_Quit(int exitCode)
{
    LOGI("Quit");
}

void (*PhotonView_RPCFCN)(uintptr_t, Il2CppString*, int, Il2CppArraySize*);
void _PhotonView_RPCFCN(uintptr_t instance, Il2CppString* methodName, int target, Il2CppArraySize* parameters)
{
    auto name = to_string(methodName);

    LOGE("[ ===== PhotonView::RPC ===== ]");
    LOGE("Method: %s", name.c_str());

    Il2CppObject** params = (Il2CppObject**)parameters->vector;
    for (size_t i=0;i<parameters->max_length;i++)
    {
        if (params[i] == NULL)
            continue;

        std::string name;

        if (strcmp(params[i]->klass->name, "Byte") == 0 || strcmp(params[i]->klass->name, "Int32") == 0 || strcmp(params[i]->klass->name, "Int16") == 0)
        {
            int value = *(int*)API::il2cpp_object_unbox(params[i]);

            name += params[i]->klass->name;

            name += "(" + std::to_string(value) + ")";
        } else if (strcmp(params[i]->klass->name, "String") == 0)
        {
            name += "string(" + to_string((Il2CppString*)params[i]) + ")";
        } else if (strcmp(params[i]->klass->name, "Vector3") == 0)
        {
            Vector3 value = *(Vector3*)API::il2cpp_object_unbox(params[i]);

            name += "(" + std::to_string(value.X) + ", " + std::to_string(value.Y) + ", " + std::to_string(value.Z) + ")";
        } else
        {
            name += params[i]->klass->name;
        }

        LOGE("Params: %s", name.c_str());
    }

    if (Menu.Weapon.bHitKill)
    {
        if (name.find("IIIIIIIIIIIIIIIII") != std::string::npos || name.find("RPCTakeDamage") != std::string::npos)
        {
            float damage = 300.0f;

            params[0] = API::il2cpp_value_box(Single_class, &damage);
        }
    }

    PhotonView_RPCFCN(instance, methodName, target, parameters);
}

void (*bl_TankFunctions_LateUpdate)(uintptr_t);
struct _Pair16 { uint64_t a, b; };
typedef int (*CryptoIntDecrypt_t)(uint64_t, uint64_t, void*);
typedef _Pair16 (*CryptoFloatEncrypt_t)(float, void*);
typedef float (*CryptoFloatDecrypt_t)(uint64_t, uint64_t, void*);
static CryptoIntDecrypt_t g_CryptoIntDecrypt = NULL;
static CryptoFloatEncrypt_t g_CryptoFloatEncrypt = NULL;
static CryptoFloatDecrypt_t g_CryptoFloatDecrypt = NULL;
static std::atomic<int> g_tankUpdLog{0};

// 1.9.66 tank fire logic (controller class dump 108382, ShootLogic @0x2673CEC):
//  CryptoInt @0xE4 = max shots before reload, CryptoInt @0x128 = shots-fired
//  counter (firing allowed while counter < max). CryptoFloat @0x28 = reload
//  seconds (ctor default 5.0), passed to the gun component's StartReload(float)
//  right after each shot. (Old code wrote 2/2 -> 2<2 false -> firing blocked;
//  and wrote ObscuredFloat @0x5C=0.1 which is NOT the reload time.)
// [repack105] Tank infinity ammo by FREEZING legit values: snapshot decrypted
// max-bullets/counter once per tank instance and re-encrypt the same pair every
// tick (instead of changing them to 999999/0).
static int s_tankFrozenMax105 = 0;
static int s_tankFrozenCounter105 = 0;
static uintptr_t s_tankFrozenInst105 = 0;
static void _OctoTankFreezeAmmo105(uintptr_t inst)
{
    if (!inst || !CryptoInt_CryptoInt) return;
    if (s_tankFrozenInst105 != inst || s_tankFrozenMax105 <= 0)
    {
        int mx105 = 10, ctr105 = 0;
        if (g_CryptoIntDecrypt)
        {
            uint64_t a1 = *(uint64_t*)(inst + OFF_Tank_CryptoInt1), b1 = *(uint64_t*)(inst + OFF_Tank_CryptoInt1 + 8);
            uint64_t a2 = *(uint64_t*)(inst + OFF_Tank_CryptoInt2), b2 = *(uint64_t*)(inst + OFF_Tank_CryptoInt2 + 8);
            mx105 = g_CryptoIntDecrypt(a1, b1, NULL);
            ctr105 = g_CryptoIntDecrypt(a2, b2, NULL);
        }
        if (mx105 <= 0 || mx105 > 1000000) mx105 = 10;
        if (ctr105 < 0 || ctr105 >= mx105) ctr105 = 0;
        s_tankFrozenMax105 = mx105;
        s_tankFrozenCounter105 = ctr105;
        s_tankFrozenInst105 = inst;
    }
    CryptoInt_CryptoInt(inst + OFF_Tank_CryptoInt1, s_tankFrozenMax105);
    CryptoInt_CryptoInt(inst + OFF_Tank_CryptoInt2, s_tankFrozenCounter105);
}

// [repack111] CryptoInt encrypt-by-RVA fallback @0x259C49C (returns pair):
// CryptoInt_CryptoInt is resolved by an obfuscated garbage class name and is
// likely NULL, which silently disabled the tank hack. Prefer the ctor when
// present, else write the encrypted pair directly (same as ShootLogic does).
static _Pair16 (*g_CryptoIntEncrypt110)(int, void *) = NULL;
static void _OctoTankWriteInt110(uintptr_t inst110, uintptr_t off110, int val110)
{
    if (!inst110) return;
    if (CryptoInt_CryptoInt) { CryptoInt_CryptoInt(inst110 + off110, val110); return; }
    if (g_CryptoIntEncrypt110)
    {
        _Pair16 p110 = g_CryptoIntEncrypt110(val110, NULL);
        *(uint64_t *)(inst110 + off110) = p110.a;
        *(uint64_t *)(inst110 + off110 + 8) = p110.b;
    }
}

// [repack110] Tank Hack ported from the older external source (offsets updated):
// external hooked RTC_TankGunController.Update and every frame wrote
// CryptoInt = rand(1000..9999) (+ a float). In 1.9.66 TankController the ammo
// gate in ShootLogic (0x2673D98) is counter(0x128) < max(0xE4), so we write
// max = plausible random each tick and counter = 0; the legit pair is
// snapshotted on first use and restored when the toggle goes off. (External's
// float@0xFC has no safe 1.9.66 equivalent - 0xFC is inside a pointer here;
// reload speed stays on the existing StartReload/FireRate hooks.)
static uintptr_t s_tankHackInst110 = 0;
static int s_tankHackMax110 = 0, s_tankHackCtr110 = 0;
static bool s_tankHackWasOn110 = false;
static void _OctoTankHack110(uintptr_t inst)
{
    if (!inst) return;
    if (Menu.tank.bTankHack)
    {
        if (s_tankHackInst110 != inst)
        {
            s_tankHackMax110 = 10; s_tankHackCtr110 = 0;
            if (g_CryptoIntDecrypt)
            {
                uint64_t a1 = *(uint64_t *)(inst + OFF_Tank_CryptoInt1), b1 = *(uint64_t *)(inst + OFF_Tank_CryptoInt1 + 8);
                uint64_t a2 = *(uint64_t *)(inst + OFF_Tank_CryptoInt2), b2 = *(uint64_t *)(inst + OFF_Tank_CryptoInt2 + 8);
                int m110 = g_CryptoIntDecrypt(a1, b1, NULL), c110 = g_CryptoIntDecrypt(a2, b2, NULL);
                if (m110 > 0 && m110 <= 1000000) s_tankHackMax110 = m110;
                if (c110 >= 0 && c110 < 1000000) s_tankHackCtr110 = c110;
            }
            s_tankHackInst110 = inst;
        }
        static uint32_t s_lcg110 = 22222;
        s_lcg110 = s_lcg110 * 1103515245u + 12345u;
        _OctoTankWriteInt110(inst, OFF_Tank_CryptoInt1, 1000 + (int)((s_lcg110 >> 16) % 9000));
        _OctoTankWriteInt110(inst, OFF_Tank_CryptoInt2, 0);
        s_tankHackWasOn110 = true;
    }
    else if (s_tankHackWasOn110 && s_tankHackInst110 == inst)
    {
        _OctoTankWriteInt110(inst, OFF_Tank_CryptoInt1, s_tankHackMax110);
        _OctoTankWriteInt110(inst, OFF_Tank_CryptoInt2, s_tankHackCtr110);
        s_tankHackWasOn110 = false;
        LOGI("[Tank110] restored legit ammo max=%d ctr=%d", s_tankHackMax110, s_tankHackCtr110);
    }
}

void _bl_TankFunctions_LateUpdate(uintptr_t instance)
{
    if (instance)
    {
        int n = g_tankUpdLog.fetch_add(1);
        if (n < 5) LOGI("[Fix42] tank Update #%d inst=%p inf=%d fr=%d", n, (void*)instance, (int)Menu.tank.bInfinityBullet, (int)Menu.tank.bFireRate);

        _OctoTankHack110(instance); // [repack110] external-style tank hack
        if (!Menu.tank.bTankHack && Menu.tank.bInfinityBullet && CryptoInt_CryptoInt != NULL)
        {
            if (n < 3 && g_CryptoIntDecrypt)
            {
                uint64_t a1 = *(uint64_t*)(instance + OFF_Tank_CryptoInt1), b1 = *(uint64_t*)(instance + OFF_Tank_CryptoInt1 + 8);
                uint64_t a2 = *(uint64_t*)(instance + OFF_Tank_CryptoInt2), b2 = *(uint64_t*)(instance + OFF_Tank_CryptoInt2 + 8);
                LOGI("[Fix42] tank ammo before: max(0xE4)=%d counter(0x128)=%d", g_CryptoIntDecrypt(a1, b1, NULL), g_CryptoIntDecrypt(a2, b2, NULL));
            }
            _OctoTankFreezeAmmo105(instance); // [repack105] freeze snapshot
        }

        if (Menu.tank.bFireRate && g_CryptoFloatEncrypt != NULL)
        {
            if (n < 3 && g_CryptoFloatDecrypt)
            {
                uint64_t a = *(uint64_t*)(instance + 0x28), b = *(uint64_t*)(instance + 0x30);
                LOGI("[Fix42] tank reload(0x28) before: %f", g_CryptoFloatDecrypt(a, b, NULL));
            }
            _Pair16 v = g_CryptoFloatEncrypt(0.05f, NULL);
            *(uint64_t*)(instance + 0x28) = v.a;
            *(uint64_t*)(instance + 0x30) = v.b;
        }
    }

    bl_TankFunctions_LateUpdate(instance);
}

// [repack111] Class584 (TankController subclass) overrides Update and bypasses
// the base-class hook - give it the same treatment with its own orig pointer.
void (*Class584_Tank_Update)(uintptr_t);
void _Class584_Tank_Update(uintptr_t instance)
{
    _OctoTankHack110(instance);
    if (!Menu.tank.bTankHack && Menu.tank.bInfinityBullet && CryptoInt_CryptoInt != NULL)
        _OctoTankFreezeAmmo105(instance);
    if (Class584_Tank_Update) Class584_Tank_Update(instance);
}

float (*RTC_TankGunController_get_reloadTime)(uintptr_t);
float _RTC_TankGunController_get_reloadTime(uintptr_t instance)
{
    return Menu.tank.bFireRate ? 0.1f : RTC_TankGunController_get_reloadTime(instance);
}

// [repack75] Tank fire fixes for 1.9.66:
// - Base ShootLogic @0x2673CEC is bypassed by subclasses overriding
//   ShootLogic/Update and by PCC (its own shoot copies); hook it directly
//   by RVA so the counter refill happens on the shooting path itself.
// - Every tank shoot path (base ShootLogic tail, Class584 @0x20B3140,
//   Class1871 tail @0x2575590, PCC copies @0x214AFCC/@0x214D78C) funnels
//   into the gun component's StartReload(float) @0x23AA078 with a hardcoded
//   0.1s delay. Hook it and pass 0.01s when Tank firerate is on. (The old
//   CryptoFloat@+0x28 write targeted the wrong field: ShootLogic never
//   reads +0x28, the delay is the StartReload argument.)
void (*Tank_ShootLogic)(uintptr_t, void*);
void _Tank_ShootLogic(uintptr_t instance, void* mi)
{
    if (instance && Menu.tank.bTankHack) _OctoTankHack110(instance); // [repack111] keep counter<max on the shooting path
    if (instance && !Menu.tank.bTankHack && Menu.tank.bInfinityBullet && CryptoInt_CryptoInt != NULL)
    {
        _OctoTankFreezeAmmo105(instance); // [repack105] freeze snapshot
    }
    if (Tank_ShootLogic) Tank_ShootLogic(instance, mi);
}

void (*TankGun_StartReload)(uintptr_t, float, void*);
void _TankGun_StartReload(uintptr_t instance, float delay, void* mi)
{
    if (Menu.tank.bFireRate) delay = 0.01f;
    if (instance && Menu.tank.bTankHack) _OctoTankHack110(instance); // [repack111] reset counter after every shot
    if (TankGun_StartReload) TankGun_StartReload(instance, delay, mi);
}

// Safe List<T> element count: guards against a null backing array and a
// corrupt/stale size. Shop lists can be mid-rebuild while a scene unloads;
// dereferencing items->vector without these checks crashed single-player
// entry (repack11 periodic unlock).
static int32_t _SafeListCount(List* list)
{
    if (list == NULL || list->items == NULL)
        return 0;
    int32_t n = list->size;
    if (n < 0)
        return 0;
    if ((uintptr_t)(uint32_t)n > list->items->max_length)
        return (int32_t)list->items->max_length;
    return n;
}

static void Setbl_ItemBuy(uintptr_t instance)
{
    if (!instance)
        return;
    if (ObscuredInt_ObscuredInt != NULL)
        ObscuredInt_ObscuredInt(instance + OFF_ShopItem_PriceObscuredInt, 0); // price = 0
    if (ObscuredInt_ObscuredInt != NULL)
        ObscuredInt_ObscuredInt(instance + OFF_ShopItem_Price2, 0); // [repack98] second price @0x28 = 0
    if (ObscuredBool_ObscuredBool != NULL)
        ObscuredBool_ObscuredBool(instance + OFF_ShopItem_OwnedObscuredBool, true); // owned (candidate field, see README)
}

static void SetUnlockShop(uintptr_t offset)
{
    List* m_Items = *(List**)(offset);
    if (m_Items != NULL)
    {
        for (int32_t i=0;i<_SafeListCount(m_Items);i++)
        {
            uintptr_t bl_ItemBuy = (uintptr_t)m_Items->items->vector[i];

            Setbl_ItemBuy(bl_ItemBuy);
        }
    }
}

static void UnlockCharacterCatalogList(uintptr_t instance)
{
    List* m_CharacterCatalogList = *(List**)(instance + OFF_BlShop_CharacterCatalogList);
    if (m_CharacterCatalogList != NULL)
    {
        for (int32_t i=0;i<_SafeListCount(m_CharacterCatalogList);i++)
        {
            uintptr_t bl_CharacterCatalogShop = (uintptr_t)m_CharacterCatalogList->items->vector[i];
            if (!bl_CharacterCatalogShop)
                continue;

            List* m_PLayerItems = *(List**)(bl_CharacterCatalogShop + OFF_CharCatalogShop_Items);
            for (int32_t i=0;i<_SafeListCount(m_PLayerItems);i++)
            {
                uintptr_t bl_ItemBuy = (uintptr_t)m_PLayerItems->items->vector[i];
                if (!bl_ItemBuy)
                    continue;

                if (ObscuredInt_ObscuredInt != NULL) ObscuredInt_ObscuredInt(bl_ItemBuy + OFF_ShopItem_PriceObscuredInt, 0);

                if (ObscuredBool_ObscuredBool != NULL) ObscuredBool_ObscuredBool(bl_ItemBuy + OFF_ShopItem_OwnedObscuredBool, true);

                // ObscuredBool_ObscuredBool(bl_ItemBuy + 0x6c, true);
                // ObscuredBool_ObscuredBool(bl_ItemBuy + 0x78, true);
                // ObscuredBool_ObscuredBool(bl_ItemBuy + 0x84, true);
            }
        }
    }
}

// [repack91] Weapons stayed locked in MP with only base price@0x54/owned@0x84
// set (props/packs use base-only checks and worked). WeaponItem carries its
// own ObscuredInt @0x160 and ShopItemBase has a row of ObscuredBool flags
// @0x84..0xD8 (stride 12) — spray them all for weapons (+skins, no 0x160
// write there: skins are plain ShopItemBase, +0x160 is not theirs).
static void SetUnlockWeaponItem91(uintptr_t item, bool ownPrice)
{
    if (!item)
        return;
    Setbl_ItemBuy(item); // base price=0, owned@0x84=true
    if (ownPrice && ObscuredInt_ObscuredInt != NULL)
        ObscuredInt_ObscuredInt(item + OFF_WeaponItem_OwnPrice, 0);
    if (ObscuredBool_ObscuredBool != NULL)
    {
        uintptr_t base91 = (uintptr_t)OFF_ShopItem_OwnedObscuredBool;
        for (int k = 1; k < 8; k++)
            ObscuredBool_ObscuredBool(item + base91 + (uintptr_t)(k * 12), true);
    }
}

static void UnlockWeaponShop(uintptr_t instance)
{
    List* m_WeaponItems = *(List**)(instance + OFF_BlShop_WeaponItems);
    if (m_WeaponItems == NULL)
        return;
    for (int32_t i=0;i<_SafeListCount(m_WeaponItems);i++)
    {
        uintptr_t weaponItem = (uintptr_t)m_WeaponItems->items->vector[i];
        if (!weaponItem)
            continue;

        // The weapon itself (previously only its skins were unlocked).
        SetUnlockWeaponItem91(weaponItem, true); // [repack91]

        // All skins of this weapon.
        List* m_WeaponSkins = *(List**)(weaponItem + OFF_WeaponItem_Skins);
        if (m_WeaponSkins == NULL)
            continue;

        for (int32_t j=0;j<_SafeListCount(m_WeaponSkins);j++)
        {
            uintptr_t skinItem = (uintptr_t)m_WeaponSkins->items->vector[j];
            if (!skinItem)
                continue;

            SetUnlockWeaponItem91(skinItem, false); // [repack91]
        }
    }
}

// Catalog-shop lists (characters / accessories / emotions share the same element
// type with an Items list at +0x50). Unlock every item in every catalog.
static void UnlockCatalogShopList(uintptr_t instance, uintptr_t listOffset)
{
    List* catalogList = *(List**)(instance + listOffset);
    if (catalogList == NULL)
        return;
    for (int32_t i=0;i<_SafeListCount(catalogList);i++)
    {
        uintptr_t catalogShop = (uintptr_t)catalogList->items->vector[i];
        if (!catalogShop)
            continue;

        List* items = *(List**)(catalogShop + OFF_CharCatalogShop_Items);
        if (items == NULL)
            continue;
        for (int32_t j=0;j<_SafeListCount(items);j++)
        {
            uintptr_t item = (uintptr_t)items->items->vector[j];
            if (!item)
                continue;

            if (ObscuredInt_ObscuredInt != NULL) ObscuredInt_ObscuredInt(item + OFF_ShopItem_PriceObscuredInt, 0);
            if (ObscuredBool_ObscuredBool != NULL) ObscuredBool_ObscuredBool(item + OFF_ShopItem_OwnedObscuredBool, true);
        }
    }
}

// Full unlock: every shop category (items/cars+tank/bikes/air/craft/pets/bundles),
// all weapons + all weapon skins, character/accessory/emotion catalogs, props catalogs.
static void UnlockAllShopCategories(uintptr_t instance)
{
    if (!instance)
        return;

    SetUnlockShop(instance + OFF_BlShop_Items);
    SetUnlockShop(instance + OFF_BlShop_CarItems);    // includes tank/vehicles
    SetUnlockShop(instance + OFF_BlShop_BikeItems);
    SetUnlockShop(instance + OFF_BlShop_AirItems);
    SetUnlockShop(instance + OFF_BlShop_CraftItems);
    SetUnlockShop(instance + OFF_BlShop_PetItems);
    SetUnlockShop(instance + OFF_BlShop_BundleItems);

    UnlockWeaponShop(instance); // weapons themselves + every skin

    UnlockCatalogShopList(instance, OFF_BlShop_CharacterCatalogList);
    UnlockCatalogShopList(instance, OFF_BlShop_AccessoriesCatalogList);
    UnlockCatalogShopList(instance, OFF_BlShop_EmotionsCatalogList);

    UnlockAllCatalogItens(); // props/vehicles/player/others catalogs (via PlayerCanvas)
    _OctoUnlockRoomMenu109(); // [repack109] room spawn-menu hats/weapons
}

static bool bLoggedInAccount = false;

static FieldInfo* bl_AccountInfo_PlayFabPlayerID = NULL;

void (*bl_AccountInfo_OnRegister)(uintptr_t);
void _bl_AccountInfo_OnRegister(uintptr_t instance)
{
    bl_AccountInfo_OnRegister(instance);

    uintptr_t bl_Shop = ((uintptr_t(*)(void))(libaddress + RVA_BlShop_GetInstance))();
    if (!bl_Shop)
        return;

    Menu.Player.skinID = ((int(*)(uintptr_t))(libaddress + RVA_ObscuredInt_opImplicit_toInt))(bl_Shop + OFF_BlShop_TakeCurrentPlayer);

    bLoggedInAccount = true;
}

void (*bl_Shop_Update)(uintptr_t);
void _bl_Shop_Update(uintptr_t instance)
{
    bl_Shop_Update(instance);

    // OctoHook repack12: the repack11 periodic full-shop traversal here
    // (every 30 frames) crashed the game when entering single-player --
    // shop lists are rebuilt/destroyed during scene transitions. Unlock is
    // now manual only (menu button, pressed while the shop is stable in
    // MainMenu). Do NOT re-add periodic traversal here.
}

void (*bl_Shop_AcceptPlayer)(uintptr_t);
static int (*WeaponItem_Int0_98)(uintptr_t, void*);
static int _WeaponItem_Int0_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int0_98 ? WeaponItem_Int0_98(inst, mi) : 0; }
static int (*WeaponItem_Int1_98)(uintptr_t, void*);
static int _WeaponItem_Int1_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int1_98 ? WeaponItem_Int1_98(inst, mi) : 0; }
static int (*WeaponItem_Int2_98)(uintptr_t, void*);
static int _WeaponItem_Int2_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int2_98 ? WeaponItem_Int2_98(inst, mi) : 0; }
static int (*WeaponItem_Int3_98)(uintptr_t, void*);
static int _WeaponItem_Int3_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int3_98 ? WeaponItem_Int3_98(inst, mi) : 0; }
static int (*WeaponItem_Int4_98)(uintptr_t, void*);
static int _WeaponItem_Int4_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int4_98 ? WeaponItem_Int4_98(inst, mi) : 0; }
static int (*WeaponItem_Int5_98)(uintptr_t, void*);
static int _WeaponItem_Int5_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int5_98 ? WeaponItem_Int5_98(inst, mi) : 0; }
static int (*WeaponItem_Int6_98)(uintptr_t, void*);
static int _WeaponItem_Int6_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int6_98 ? WeaponItem_Int6_98(inst, mi) : 0; }
static int (*WeaponItem_Int7_98)(uintptr_t, void*);
static int _WeaponItem_Int7_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return 0; return WeaponItem_Int7_98 ? WeaponItem_Int7_98(inst, mi) : 0; }
static bool (*ShopItemBase_Bool0_98)(uintptr_t, void*);
static bool _ShopItemBase_Bool0_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return true; return ShopItemBase_Bool0_98 ? ShopItemBase_Bool0_98(inst, mi) : false; }
static bool (*ShopItemBase_Bool1_98)(uintptr_t, void*);
static bool _ShopItemBase_Bool1_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return true; return ShopItemBase_Bool1_98 ? ShopItemBase_Bool1_98(inst, mi) : false; }
static bool (*ShopItemBase_Bool2_98)(uintptr_t, void*);
static bool _ShopItemBase_Bool2_98(uintptr_t inst, void* mi) { if (_OctoUnlockArmed113()) return true; return ShopItemBase_Bool2_98 ? ShopItemBase_Bool2_98(inst, mi) : false; }
void (*BlShop_OpenPanel98)(uintptr_t);
void _BlShop_OpenPanel98(uintptr_t instance)
{
    if (BlShop_OpenPanel98) BlShop_OpenPanel98(instance);
    if (_OctoUnlockArmed113() && instance) UnlockAllShopCategories(instance); // [repack98] re-apply on every shop open
}

void (*PlayerTraining_OnStart102)(uintptr_t, void*);
void _PlayerTraining_OnStart102(uintptr_t inst, void* mi)
{
    if (PlayerTraining_OnStart102) PlayerTraining_OnStart102(inst, mi);
    // [repack102] automatic tutorial skip at session start: same call the
    // in-game skip button makes (OnEndTutorial(true)); guarded by
    // isStartEndGame @+0x69 and startImage @+0x58 presence.
    if (inst && libaddress && !*(bool*)(inst + 0x69) && *(void**)(inst + 0x58))
        ((void (*)(uintptr_t, bool, void *))(libaddress + RVA_PlayerTraining_OnEndTutorial))(inst, true, NULL);
}

// [repack103] unlimited chat input: TMP field @PC+0x168 limit @+0x1AC, legacy InputField @PC+0x1A0 limit @+0x134
static void _OctoChatUnlimit103(uintptr_t pc)
{
    if (!pc) return;
    uintptr_t tmpF = *(uintptr_t *)(pc + 0x168);
    if (tmpF) *(int *)(tmpF + 0x1AC) = 0;
    uintptr_t inpF = *(uintptr_t *)(pc + 0x1A0);
    if (inpF) *(int *)(inpF + 0x134) = 0;
}
void (*PlayerCanvas_Awake103)(uintptr_t, void *);
void _PlayerCanvas_Awake103(uintptr_t inst, void *mi) { if (PlayerCanvas_Awake103) PlayerCanvas_Awake103(inst, mi); _OctoChatUnlimit103(inst); }
void (*PlayerCanvas_Start103)(uintptr_t, void *);
void _PlayerCanvas_Start103(uintptr_t inst, void *mi) { if (PlayerCanvas_Start103) PlayerCanvas_Start103(inst, mi); _OctoChatUnlimit103(inst); }

// [repack103] allow < > # $ in outgoing chat (orig blocks color tags etc.)
bool (*PlayerCanvas_MsgCharsOk103)(uintptr_t, Il2CppString *, void *);
bool _PlayerCanvas_MsgCharsOk103(uintptr_t inst, Il2CppString *s, void *mi) { (void)inst; (void)s; (void)mi; return true; }

// [repack103] display sanitizer: pass raw text through (keep <color> tags)
Il2CppString *(*PlayerCanvas_Sanitize103)(uintptr_t, Il2CppString *, void *);
Il2CppString *_PlayerCanvas_Sanitize103(uintptr_t inst, Il2CppString *s, void *mi) { (void)inst; (void)mi; return s; }

// [repack103] display name: raw nick instead of PlayerN fallback for tagged nicks
Il2CppString *(*PlayerCanvas_DisplayName103)(uintptr_t, void *);
Il2CppString *_PlayerCanvas_DisplayName103(uintptr_t player, void *mi)
{
    if (player)
    {
        Il2CppString *nick = *(Il2CppString **)(player + 0x20);
        if (nick && *(int *)((char *)nick + 0x10) > 0) return nick;
    }
    return PlayerCanvas_DisplayName103 ? PlayerCanvas_DisplayName103(player, mi) : NULL;
}

// [repack103] host restrictions: force-allow flags 1..6 (CanBuild..CanSpawnNPCAggresive)
void (*BaseManager_SetRestriction103)(uintptr_t, int, bool, void *);
static bool _OctoRhOn104(int flag) // [repack104] Room Hack toggle by flag value (1=Build..6=NPC)
{
    switch (flag) { case 1: return Menu.Game.bRhBuild; case 2: return Menu.Game.bRhVehicle; case 3: return Menu.Game.bRhDJump; case 4: return Menu.Game.bRhSaveMap; case 5: return Menu.Game.bRhAttack; case 6: return Menu.Game.bRhNpc; default: return false; }
}
void _BaseManager_SetRestriction103(uintptr_t inst, int flag, bool val, void *mi)
{
    if (_OctoRhOn104(flag)) val = true; // [repack104]
    if (BaseManager_SetRestriction103) BaseManager_SetRestriction103(inst, flag, val, mi);
}

// [repack103] build gate: always allowed to spawn props
bool (*BuildManager_CanSpawn103)(uintptr_t, uintptr_t, bool, void *);
bool _BuildManager_CanSpawn103(uintptr_t inst, uintptr_t obj, bool b, void *mi) { if (Menu.Game.bRhBuild) return true; return BuildManager_CanSpawn103 ? BuildManager_CanSpawn103(inst, obj, b, mi) : false; } // [repack104]

// [repack104] overhead nametag (Class918): enable richText so colored nicks render, refresh on /setnick
void (*Class918_Start104)(uintptr_t, void *);
void (*Class918_Refresh104)(uintptr_t, void *);
static uintptr_t s_nametag918_104[32];
static int s_nametag918Count104 = 0;
static void _Octo918Track104(uintptr_t inst)
{
    if (!inst) return;
    for (int i = 0; i < s_nametag918Count104; i++) if (s_nametag918_104[i] == inst) return;
    if (s_nametag918Count104 < 32) s_nametag918_104[s_nametag918Count104++] = inst;
}
static void _Octo918Rich104(uintptr_t inst)
{
    if (!inst || !libaddress) return;
    uintptr_t tc918 = *(uintptr_t *)(inst + 0x20);
    if (tc918) ((void (*)(uintptr_t, bool, void *))(libaddress + RVA_TMPText_SetRichText))(tc918, true, NULL);
}
void _Class918_Start104(uintptr_t inst, void *mi) { if (Class918_Start104) Class918_Start104(inst, mi); _Octo918Track104(inst); _Octo918Rich104(inst); }
void _Class918_Refresh104(uintptr_t inst, void *mi) { if (Class918_Refresh104) Class918_Refresh104(inst, mi); _Octo918Rich104(inst); }
void _OctoRefreshLocalNametag104()
{
    if (!libaddress || !s_PlayerNetworkLocalPlayer) return;
    uintptr_t pn104 = *(uintptr_t *)(s_PlayerNetworkLocalPlayer + OFF_BlPlayerSetup_PlayerNetwork);
    if (!pn104) return;
    uintptr_t pv104 = *(uintptr_t *)(pn104 + 0xA0);
    if (!pv104) return;
    uintptr_t localOwner104 = *(uintptr_t *)(pv104 + 0x80);
    for (int i = 0; i < s_nametag918Count104; i++)
    {
        uintptr_t inst104 = s_nametag918_104[i];
        if (!inst104) continue;
        if (!((bool (*)(uintptr_t, void *))(libaddress + RVA_Object_op_Implicit))(inst104, NULL)) continue; // destroyed?
        uintptr_t pv2 = ((uintptr_t (*)(uintptr_t, void *))(libaddress + RVA_MonoBehaviourPun_get_photonView))(inst104, NULL);
        if (!pv2 || *(uintptr_t *)(pv2 + 0x80) != localOwner104) continue;
        if (Class918_Refresh104) Class918_Refresh104(inst104, NULL);
        _Octo918Rich104(inst104);
    }
}

bool (*CanGetOrig0_105)(uintptr_t, bool, void*);
bool _CanGet0_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig0_105 ? CanGetOrig0_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig1_105)(uintptr_t, bool, void*);
bool _CanGet1_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig1_105 ? CanGetOrig1_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig2_105)(uintptr_t, bool, void*);
bool _CanGet2_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig2_105 ? CanGetOrig2_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig3_105)(uintptr_t, bool, void*);
bool _CanGet3_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig3_105 ? CanGetOrig3_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig4_105)(uintptr_t, bool, void*);
bool _CanGet4_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig4_105 ? CanGetOrig4_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig5_105)(uintptr_t, bool, void*);
bool _CanGet5_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig5_105 ? CanGetOrig5_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig6_105)(uintptr_t, bool, void*);
bool _CanGet6_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig6_105 ? CanGetOrig6_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig7_105)(uintptr_t, bool, void*);
bool _CanGet7_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig7_105 ? CanGetOrig7_105(inst, arg, mi) : false; } // [repack105]
bool (*CanGetOrig8_105)(uintptr_t, bool, void*);
bool _CanGet8_105(uintptr_t inst, bool arg, void* mi) { if (Menu.Game.bPrivateBypass) return true; return CanGetOrig8_105 ? CanGetOrig8_105(inst, arg, mi) : false; } // [repack105]
void _bl_Shop_AcceptPlayer(uintptr_t instance)
{
    bl_Shop_AcceptPlayer(instance);

    Menu.Player.skinID = ((int(*)(uintptr_t))(libaddress + RVA_ObscuredInt_opImplicit_toInt))(instance + OFF_BlShop_TakeCurrentPlayer);

    // [repack91] re-apply armed Unlock ALL once login/catalogs are in
    // (in MP the weapon list fills in only after PlayFab login)
    if (_OctoUnlockArmed113())
        UnlockAllShopCategories(instance);
}

void (*bl_Shop_Start)(uintptr_t);
void _bl_Shop_Start(uintptr_t instance)
{
    bl_Shop_Start(instance);

    if (bLoggedInAccount)
        ObscuredInt_ObscuredInt(instance + OFF_BlShop_TakeCurrentPlayer, Menu.Player.skinID);

    // [repack91] re-apply armed Unlock ALL after shop (re)build
    if (_OctoUnlockArmed113())
        UnlockAllShopCategories(instance);
}

void (*Rocket_Start)(uintptr_t);
void _Rocket_Start(uintptr_t instance)
{
    if (!instance)
        return;

    Rocket_Start(instance);

    auto ExplodeSettings = *(uintptr_t*)(instance + OFF_Rocket_ExplodeSettings);
    if (ExplodeSettings)
    {
        float damage = *(float *)(ExplodeSettings + OFF_ExplodeSettings_Damage);
        float max_damage = *(float *)(ExplodeSettings + OFF_ExplodeSettings_MaxDamage);

        uintptr_t multiplierDamage = ExplodeSettings + OFF_ExplodeSettings_MultiplierDamage;
        uintptr_t multiplierForce = ExplodeSettings + OFF_ExplodeSettings_MultiplierForce;
        uintptr_t m_ExplosionForcee = ExplodeSettings + OFF_ExplodeSettings_ExplosionForce;
        uintptr_t m_ExplosionRadiuss = ExplodeSettings + OFF_ExplodeSettings_ExplosionRadius;
        float m_ExplosionForcePlayer = *(float*)(ExplodeSettings + OFF_ExplodeSettings_ExplosionForcePlayer);

        int type = *(int*)(instance + OFF_Rocket_Type);

        LOGE("===== Rocket =====");
        LOGE("damage: %f", damage);
        LOGE("max damage: %f", max_damage);
        LOGE("multiplier Damage: %f", ((float(*)(uintptr_t))(libaddress + RVA_ObscuredFloat_opImplicit_toFloat))(multiplierDamage));
        LOGE("multiplier Force: %f", ((float(*)(uintptr_t))(libaddress + RVA_ObscuredFloat_opImplicit_toFloat))(multiplierForce));
        LOGE("explosion Force: %f", ((float(*)(uintptr_t))(libaddress + RVA_ObscuredFloat_opImplicit_toFloat))(m_ExplosionForcee));
        LOGE("explosion Radius: %f", ((float(*)(uintptr_t))(libaddress + RVA_ObscuredFloat_opImplicit_toFloat))(m_ExplosionRadiuss));
        LOGE("explosion force player: %f", m_ExplosionForcePlayer);

        // LOGE("Type: %d", type);

        if (type == 0)
        {
            bool isMine = *(bool*)(instance + OFF_Rocket_IsMine);
            {
                auto& explosion = s_WeaponExplossionSettingsList[isMine ? 0 : 1];

                // Damage
                // *(float *)(ExplodeSettings + 0x10) = 100.0f + explosion.damage.x;

                ObscuredFloat_ObscuredFloat(multiplierDamage, explosion.damage.X);

                // m_MaxDamage
                // if (isMine)
                    // *(float *)(ExplodeSettings + 0x14) = 1000.0f;

                // m_ExplosionForcePlayer
                *(float *)(ExplodeSettings + OFF_ExplodeSettings_ExplosionForcePlayer) = 8000.0f + explosion.force.X;

                ObscuredFloat_ObscuredFloat(m_ExplosionRadiuss, 15.0f + explosion.radius.X);
                ObscuredFloat_ObscuredFloat(m_ExplosionForcee, 8000.0f + explosion.force.X);
            }
        }
    }
}


void (*Rocket_Update)(uintptr_t);
void _Rocket_Update(uintptr_t instance)
{
    Rocket_Update(instance);

    if (!(*(bool*)(instance + OFF_Rocket_IsMine)))
        return;

    uintptr_t camera = ((uintptr_t(*)(void))(libaddress + RVA_Camera_get_main))();
    if (!camera || !s_PlayerNetworkLocalPlayer)
        return;

    auto target = getPlayerDir(camera, s_PlayerNetworkLocalPlayer, Menu.Weapon.fov);
    if (!target)
        return;

    auto transform = ((uintptr_t(*)(uintptr_t))(Component_get_transform->methodPointer))(instance);

    uintptr_t Animator = *(uintptr_t*)(target + OFF_BlPlayerSetup_Animator);
    if (!Animator)
        return;

    uintptr_t HipTransform = ((uintptr_t(*)(uintptr_t, int))(libaddress + RVA_Animator_GetBoneTransform))(Animator, 10);
    if (!HipTransform)
        return;

    Vector3 rocketPos = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(transform);
    Vector3 position = ((Vector3(*)(uintptr_t))(Transform_get_position->methodPointer))(HipTransform);

    Vector3 direction = Vector3::Normalized(position - rocketPos);

    auto Rigidbody_Type = invoke<Il2CppObject*>(Type_GetType, NULL, API::il2cpp_string_new("UnityEngine.Rigidbody, UnityEngine"));

    auto gameObject = invoke<Il2CppObject*>(Component_get_gameObject, (Il2CppObject*)instance);

    auto Rigidbody = invoke<Il2CppObject*>(GameObject_GetComponent, gameObject, Rigidbody_Type);
    if (Rigidbody != NULL)
    {
        LOGI("OKK: %.2f, %.2f, %.2f", direction.X, direction.Y, direction.Z);

        Vector3 currentVelocity = ((Vector3(*)(Il2CppObject*))(libaddress + RVA_Rigidbody_get_velocity))(Rigidbody);

        float speed = Vector3::Magnitude(currentVelocity);

        direction.X *= speed;
        direction.Y *= speed;
        direction.Z *= speed;


        float dt = libaddress ? ((float(*)(void))(libaddress + RVA_Time_get_deltaTime))() : 0.016f; // patched: standalone guard
        if (dt <= 0.0f) dt = 0.016f;

        Vector3 newDir = Vector3::Slerp(currentVelocity, direction, dt * Menu.Weapon.fovMissile);

        ((void(*)(Il2CppObject*, Vector3))(libaddress + RVA_Rigidbody_set_velocity))(Rigidbody, newDir);
    }
}


void (*OnResponse)(uintptr_t, Il2CppString*, uintptr_t);
void _OnResponse(uintptr_t instance, Il2CppString* response, uintptr_t reqContainer)
{
    if (response)
    {
        auto ApiEndpoint = *(Il2CppString**)(reqContainer + 0x10);
        auto FullURL = *(Il2CppString**)(reqContainer + 0x14);

        LOGE("ApiEndpoint: %s", to_string(ApiEndpoint).c_str());
        LOGE("FullURL: %s", to_string(FullURL).c_str());

        std::string str = to_string(response);

        std::string alvo = "\"isBanned\":false";
        std::string novo = "\"isBanned\":true";
        
        size_t pos = str.find(alvo);
        
        if (pos != std::string::npos) {
            str.replace(pos, alvo.length(), novo);
        }

        LOGE("JsonResponse: %s", str.c_str());

        response = API::il2cpp_string_new(str.c_str());
    }
    OnResponse(instance, response, reqContainer);
}

static bool _TransportIsMine42(uintptr_t inst)
{
    if (!inst) return false;
    uintptr_t pv = *(uintptr_t*)(inst + OFF_PvCache); // 0x20
    return pv && *(bool*)(pv + OFF_PhotonView_IsMine);     // 0x68
}

void (*Transport_Start)(uintptr_t);
void _Transport_Start(uintptr_t instance)
{
    if (Transport_Start) Transport_Start(instance);

    if (instance)
    {
        s_VehicleList.push_back(instance);
        if (_TransportIsMine42(instance) && s_LocalVehicle != instance)
        {
            s_LocalVehicle = instance;
            LOGI("[Fix42] own vehicle tracked %p", (void*)instance);
        }
    }
}

void (*Transport_OnDestroy)(uintptr_t);
void _Transport_OnDestroy(uintptr_t instance)
{
    if (instance && s_LocalVehicle == instance)
        s_LocalVehicle = 0;

    if (instance)
        s_VehicleList.erase(std::remove(s_VehicleList.begin(), s_VehicleList.end(), instance), s_VehicleList.end());

    if (Transport_OnDestroy) Transport_OnDestroy(instance);
}

// Car God (repack57): Transport.OnDeath is the MP vehicle death entry.
// When enabled and the dying vehicle is ours, skip the death sequence
// entirely (vehicle stays active/drivable).
void (*Transport_OnDeath)(uintptr_t);
static std::atomic<int> g_carGodBlockLog{0};
void _Transport_OnDeath(uintptr_t instance)
{
    if (instance && Menu.tank.bCarGod && (instance == s_LocalVehicle || _TransportIsMine42(instance)))
    {
        int n = g_carGodBlockLog.fetch_add(1);
        if (n < 10) LOGI("[Fix42] CarGod: blocked OnDeath vehicle=%p", (void*)instance);
        return;
    }
    if (Transport_OnDeath) Transport_OnDeath(instance);
}

// [repack111] Car God Mode, external-source style: Class1891(=Transport).
// RPCTakeDamage(float,Vector3) @0x2584A14 returns immediately while enabled,
// so vehicles take no RPC damage at all (our old hook only blocked OnDeath).
void (*Transport_RPCTakeDamage)(uintptr_t, float, Vector3, void *);
void _Transport_RPCTakeDamage(uintptr_t inst111, float dmg111, Vector3 pos111, void *mi111)
{
    if (inst111 && Menu.tank.bCarGod) return;
    if (Transport_RPCTakeDamage) Transport_RPCTakeDamage(inst111, dmg111, pos111, mi111);
}

// ---- Photon Protect (repack59): inbound event guard ----
// PhotonNetwork.OnEvent @0x3C3C190 receives EVERY incoming RaiseEvent,
// including RPCs (event code 200, method name in param[245] per PUN2 flow).
// When Menu.Game.bPhotonProtect is on we drop:
//  - RPCs whose method-name string matches grief patterns (camera/chat/
//    teleport/spectate) -- blocks forced-camera / chat-RPC hijacks;
//  - any event arriving faster than 80/sec from a single sender (flood /
//    chat-spam crash protection; server actor 0 exempt);
//  - events carrying an absurdly long string param (>2000 chars).
// Everything else passes through untouched. Drops are logged (throttled).
void (*PhotonNetwork_OnEvent)(void*);
static Il2CppObject* (*EventData_get_Item)(void*, uint8_t, void*) = NULL;
static std::atomic<int> g_ppDropLog{0};
static std::atomic<int> g_ppRpcLog{0};
static std::map<int, std::deque<int64_t>> g_ppRate;
static std::set<std::string> g_ppSeenMethods;

static std::string _EvParamStr(void* ev, uint8_t key)
{
    if (!EventData_get_Item || !ev) return "";
    // repack61: never probe events without a Parameters dictionary
    // (internal/server events may carry null params; calling into managed
    // code with a pending exception state can poison later dispatch).
    if (*(void**)((char*)ev + 0x18) == NULL) return "";
    Il2CppObject* v = EventData_get_Item(ev, key, NULL);
    if (!v) return "";
    void* klass = *(void**)v;
    if (!klass) return "";
    const char* kn = *(const char**)((char*)klass + 16);
    if (!kn || strcmp(kn, "String") != 0) return "";
    return to_string((Il2CppString*)v);
}

static bool _StrHasCI(const std::string& s, const char* pat)
{
    size_t pl = strlen(pat);
    if (s.size() < pl) return false;
    for (size_t i = 0; i + pl <= s.size(); i++)
    {
        size_t j = 0;
        while (j < pl && tolower((unsigned char)s[i + j]) == tolower((unsigned char)pat[j])) j++;
        if (j == pl) return true;
    }
    return false;
}

static bool _PPNameBlocked(const std::string& m)
{
    static const char* pats[] = {"camera", "chat", "teleport", "spectate"};
    for (auto p : pats) if (_StrHasCI(m, p)) return true;
    return false;
}

static void _PhotonNetwork_OnEvent(void* ev)
{
    if (ev)
    {
        uint8_t code = *(uint8_t*)((char*)ev + 0x10);
        int sender = *(int*)((char*)ev + 0x24);
        bool prot = Menu.Game.bPhotonProtect;

        if (code == 200)
        {
            std::string m = _EvParamStr(ev, 245);
            if (!m.empty())
            {
                if (g_ppSeenMethods.insert(m).second && g_ppSeenMethods.size() <= 200)
                {
                    int n = g_ppRpcLog.fetch_add(1);
                    if (n < 100) LOGI("[Fix42] pp RPC method seen from=%d name=%s", sender, m.c_str());
                }
                // repack61: skin-related RPCs are NEVER blocked (regression guard)
                if (prot && _PPNameBlocked(m) && !_StrHasCI(m, "skin"))
                {
                    int n = g_ppDropLog.fetch_add(1);
                    if (n < 20) LOGI("[Fix42] pp BLOCKED RPC from=%d method=%s", sender, m.c_str());
                    return;
                }
            }
            else if (prot)
            {
                // param[245] not a string (e.g. viewId) -- scan likely keys for a grief-name string
                static const uint8_t keys[] = {244, 246, 247, 248};
                for (uint8_t k : keys)
                {
                    std::string s = _EvParamStr(ev, k);
                    if (!s.empty() && _PPNameBlocked(s) && !_StrHasCI(s, "skin"))
                    {
                        int n = g_ppDropLog.fetch_add(1);
                        if (n < 20) LOGI("[Fix42] pp BLOCKED RPC(prob) from=%d key=%d str=%s", sender, (int)k, s.c_str());
                        return;
                    }
                }
            }
        }
        else if (prot)
        {
            // huge-string guard for non-RPC events (chat payloads etc.)
            static const uint8_t keys[] = {0, 1, 2};
            for (uint8_t k : keys)
            {
                std::string s = _EvParamStr(ev, k);
                if (s.size() > 2000)
                {
                    int n = g_ppDropLog.fetch_add(1);
                    if (n < 20) LOGI("[Fix42] pp BLOCKED huge-string event code=%d from=%d len=%zu", (int)code, sender, s.size());
                    return;
                }
            }
        }

        if (prot && sender != 0)
        {
            struct timespec ts;
            clock_gettime(CLOCK_MONOTONIC, &ts);
            int64_t nowms = (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
            auto& dq = g_ppRate[sender];
            while (!dq.empty() && dq.front() < nowms - 1000) dq.pop_front();
            dq.push_back(nowms);
            if (dq.size() > 150)
            {
                int n = g_ppDropLog.fetch_add(1);
                if (n < 20) LOGI("[Fix42] pp BLOCKED flood code=%d from=%d", (int)code, sender);
                return;
            }
            if (g_ppRate.size() > 512) g_ppRate.clear();
        }
    }

    PhotonNetwork_OnEvent(ev);
}

// ---- Spawn Hack (repack60): bl_BuildManager spawn gate ----
// canspawn() is the prop-placement gate; restoreDelay(0x38)/durationSpawn(0x3C)
// are the spawn animation/restore timers, b_ReadyToSpawn(0x68) the ready flag.
bool (*bl_BuildManager_canspawn)(uintptr_t, uintptr_t, bool, void*);
static std::atomic<int> g_spawnHackLog{0};
bool _bl_BuildManager_canspawn(uintptr_t inst, uintptr_t arg0, bool arg1, void* mi)
{
    if (inst && Menu.Game.bSpawnHack)
    {
        *(float*)(inst + 0x38) = 0.0f; // restoreDelay
        *(float*)(inst + 0x3C) = 0.0f; // durationSpawn
        *(bool*)(inst + 0x68) = true;  // b_ReadyToSpawn
        int n = g_spawnHackLog.fetch_add(1);
        if (n < 5) LOGI("[Fix42] SpawnHack: canspawn forced inst=%p rd=%f ds=%f", (void*)inst, *(float*)(inst + 0x38), *(float*)(inst + 0x3C));
        return true;
    }
    return bl_BuildManager_canspawn(inst, arg0, arg1, mi);
}

// [repack62] Spawn Hack strengthen: StartToNextSpawn (@0x21C716C) ends by
// writing b_ReadyToSpawn(0x68)=false and starting the ReadyToSpawnObject
// coroutine whose wait comes from restoreDelay/durationSpawn. Zero the timers
// BEFORE the original (coroutine captures 0) and force ready right after.
void (*bl_BuildManager_StartToNextSpawn)(uintptr_t, void*);
void _bl_BuildManager_StartToNextSpawn(uintptr_t inst, void* mi)
{
    if (inst && Menu.Game.bSpawnHack)
    {
        *(float*)(inst + 0x38) = 0.0f; // restoreDelay
        *(float*)(inst + 0x3C) = 0.0f; // durationSpawn
    }
    if (bl_BuildManager_StartToNextSpawn) bl_BuildManager_StartToNextSpawn(inst, mi); // [repack63] orig-null guard
    if (inst && Menu.Game.bSpawnHack)
    {
        *(float*)(inst + 0x38) = 0.0f;
        *(float*)(inst + 0x3C) = 0.0f;
        *(bool*)(inst + 0x68) = true; // b_ReadyToSpawn
        int n = g_spawnHackLog.fetch_add(1);
        if (n < 5) LOGI("[Fix42] SpawnHack: StartToNextSpawn forced ready inst=%p", (void*)inst);
    }
}

// [repack66] InfJump: movement CheckGround @0x208CCA8 raycasts down and
// writes isGrounded(bool @+0x11C). For the LOCAL controller force it true
// after the original runs, so the jump button works mid-air on press.
void (*Movement_CheckGround)(uintptr_t, void*);
void _Movement_CheckGround(uintptr_t inst, void* mi)
{
    if (Movement_CheckGround) Movement_CheckGround(inst, mi);
    if (!Menu.Game.bInfJump || !inst) return;
    // [repack75] force isGrounded for every movement controller: the old
    // rb-equality local check could silently miss the local controller
    // (leaving only the game's native double jump). Remote controllers are
    // network-driven, so forcing their flag is cosmetic at worst.
    *(bool*)(inst + 0x11C) = true; // isGrounded
    uintptr_t rb = *(uintptr_t*)(inst + 0x20); // movement.Rigidbody field
    if (rb && s_PlayerNetworkLocalPlayer)
    {
        uintptr_t pn = *(uintptr_t*)(s_PlayerNetworkLocalPlayer + OFF_BlPlayerSetup_PlayerNetwork);
        uintptr_t localRb = pn ? *(uintptr_t*)(pn + OFF_PlayerNetwork_Rigidbody) : 0;
        if (localRb && rb == localRb)
            g_movementInst66 = inst;
    }
}

// [repack76] NOTE: the repack75 direct Update hook (@0x208CF4C) was removed —
// hooking this hot per-frame method correlated with the game hanging on
// the loading screen. The CheckGround force above (now for every
// controller, no rb-equality miss) carries the InfJump fix on its own.

// [repack62] No Chat CD in the NATIVE chat: PlayerCanvas sender @0x2160BA8
// gates on ObscuredBool @+0x308 ("ready" flag); sending flips it false and a
// coroutine restores it after the cooldown. Force it true before each send.
void (*PlayerCanvas_SendChat)(Il2CppObject*, uint8_t, void*);
struct ObscuredBool62 { uint32_t v[3]; };
void (*Class1726_EnterChat97)(uintptr_t, uintptr_t, void*);
void _Class1726_EnterChat97(uintptr_t inst, uintptr_t field, void* mi)
{
    // [repack97] real chat send entry (Class1726): reads InputField.m_Text @+0x180,
    // RPCs "Chat" to all. Intercept slash commands here.
    if (inst && field && libaddress)
    {
        *(int *)(field + 0x134) = 0; // [repack103] InputField.characterLimit = 0 (unlimited)
        Il2CppString* txt = *(Il2CppString**)(field + 0x180); // InputField.m_Text
        std::string msg = _OctoStr95(txt);
        if (!msg.empty() && msg[0] == '/' && msg.rfind("/setnick", 0) == 0 && (msg.size() == 8 || msg[8] == ' ' || msg[8] == '\t'))
        {
            std::string name = msg.size() > 8 ? msg.substr(8) : "";
            size_t b = name.find_first_not_of(" \t\r\n");
            size_t e = name.find_last_not_of(" \t\r\n");
            name = (b == std::string::npos) ? "" : name.substr(b, e - b + 1);
            if (!name.empty())
            {
                _OctoSetNick95(name);
                // local-only chat line via the game's own AddChat display path
                uintptr_t player = ((uintptr_t(*)(void*))(libaddress + RVA_PhotonNetwork_get_LocalPlayer))(NULL);
                uintptr_t view = ((uintptr_t(*)(uintptr_t, void*))(libaddress + RVA_MonoBehaviourPun_get_photonView))(inst, NULL);
                struct Info97 { uintptr_t view; uintptr_t sender; double ts; };
                Info97 info97; info97.view = view; info97.sender = player; info97.ts = 0.0;
                ((void(*)(uintptr_t, Il2CppString*, void*, void*))(libaddress + RVA_Class1726_AddChat))(inst, API::il2cpp_string_new("Nick Changed"), &info97, NULL);
            }
            ((void(*)(uintptr_t, Il2CppString*, void*))(libaddress + RVA_InputField_set_text))(field, API::il2cpp_string_new(""), NULL);
            return; // consumed: not sent to chat
        }
    }
    if (Class1726_EnterChat97) Class1726_EnterChat97(inst, field, mi);
}

void (*PlayerCanvas_EnterMessage98)(uintptr_t, uintptr_t, void*);
void _PlayerCanvas_EnterMessage98(uintptr_t inst, uintptr_t field, void* mi)
{
    // [repack98] HUD chat send entry (PlayerCanvas.EnterMessage): text @field+0x180.
    if (inst && field && libaddress)
    {
        *(int *)(field + 0x134) = 0; // [repack103] InputField.characterLimit = 0 (unlimited)
        Il2CppString* txt = *(Il2CppString**)(field + 0x180); // InputField.m_Text
        std::string msg = _OctoStr95(txt);
        if (!msg.empty() && msg[0] == '/' && msg.rfind("/setnick", 0) == 0 && (msg.size() == 8 || msg[8] == ' ' || msg[8] == '\t'))
        {
            std::string name = msg.size() > 8 ? msg.substr(8) : "";
            size_t b = name.find_first_not_of(" \t\r\n");
            size_t e = name.find_last_not_of(" \t\r\n");
            name = (b == std::string::npos) ? "" : name.substr(b, e - b + 1);
            if (!name.empty())
            {
                _OctoSetNick95(name);
                ((void(*)(uintptr_t, Il2CppString*, Il2CppString*, int, void*))(libaddress + RVA_PlayerCanvas_DisplayChat))(inst, API::il2cpp_string_new(name.c_str()), API::il2cpp_string_new("Nick Changed"), 0, NULL);
            }
            ((void(*)(uintptr_t, Il2CppString*, void*))(libaddress + RVA_InputField_set_text))(field, API::il2cpp_string_new(""), NULL);
            return; // consumed: not sent to chat
        }
    }
    if (PlayerCanvas_EnterMessage98) PlayerCanvas_EnterMessage98(inst, field, mi);
}

void _PlayerCanvas_SendChat(Il2CppObject* self, uint8_t arg, void* mi)
{
    if (self && Menu.Game.bNoChatCD && libaddress)
    {
        auto conv = (ObscuredBool62 (*)(bool, void*))(libaddress + _RelOff(0xC2B2AE3D26380A67ULL)); // ObscuredBool.op_Implicit(bool)
        ObscuredBool62 v = conv(true, NULL);
        memcpy((char*)self + 0x308, &v, sizeof(v));
        // keep the input fields usable while the bypassed cooldown would run
        auto setEnabled = (void (*)(Il2CppObject*, bool, void*))(libaddress + _RelOff(0xC2B2AE3D23872657ULL)); // Behaviour.set_enabled
        Il2CppObject* tmpInput = *(Il2CppObject**)((uintptr_t)self + 0x168); // TMP_InputField
        if (tmpInput) setEnabled(tmpInput, true, NULL);
        Il2CppObject* legacyInput = *(Il2CppObject**)((uintptr_t)self + 0x1A0); // InputField
        if (legacyInput) setEnabled(legacyInput, true, NULL);
    }
    if (PlayerCanvas_SendChat) PlayerCanvas_SendChat(self, arg, mi); // [repack63] orig-null guard
}

// [repack78] No Chat CD hardening (dump-verified):
// - PlayerCanvas.Update @0x215B5AC: keep the ready flag @+0x308 forced true
//   every frame (sender @0x2160BA8 decrypts it via ObscuredBool @0x1ECE190
//   and returns early when false).
// - BaseManager anti-spam predicate @0x2114B98(int,double): returns true
//   ("too fast", <1.5s since last msg) and MessageMainInfo drops the msg.
//   Return false while the toggle is on so spammed messages are accepted.
void (*PlayerCanvas_Update)(uintptr_t, void*);
void _PlayerCanvas_Update(uintptr_t inst, void* mi)
{
    if (PlayerCanvas_Update) PlayerCanvas_Update(inst, mi);
    if (!inst || !Menu.Game.bNoChatCD || !libaddress) return;
    auto conv = (ObscuredBool62 (*)(bool, void*))(libaddress + _RelOff(0xC2B2AE3D26380A67ULL)); // ObscuredBool.op_Implicit(bool)
    ObscuredBool62 v = conv(true, NULL);
    memcpy((char*)inst + 0x308, &v, sizeof(v));
}

bool (*BaseManager_AntiSpam)(int32_t, double, void*);
bool _BaseManager_AntiSpam(int32_t a, double b, void* mi)
{
    if (Menu.Game.bNoChatCD) return false;
    if (BaseManager_AntiSpam) return BaseManager_AntiSpam(a, b, mi);
    return false;
}

// [repack62] Admin Spoof in the server menu: builder UpdatePlayerList
// @0x26B17A0 rebuilds the player cards under content Transform @+0x48
// (secondary @+0x50). After the original runs, append "[device | UID:...]"
// to the name Text of every card.
void (*PlayerListBuilder_Update)(Il2CppObject*, void*);

static std::string _Lower62(std::string s)
{
    for (char& c : s) c = (char)tolower((unsigned char)c);
    return s;
}

static std::string _DeviceOfPlayer62(Il2CppObject* player)
{
    auto lines = _DumpPlayerProps(*(Il2CppObject**)((uintptr_t)player + OFF_PhotonPlayer_CustomProperties));
    const char* osWords[] = {"android", "windows", "ios", "iphone", "ipad", "macintosh", "mac os", "linux", "unix", "webgl", "tizen"};
    for (auto& line : lines)
    {
        size_t eq = line.find(" = ");
        if (eq == std::string::npos) continue;
        std::string val = line.substr(eq + 3);
        std::string low = _Lower62(val);
        for (auto w : osWords)
            if (low.find(w) != std::string::npos)
                return val.size() > 28 ? val.substr(0, 28) : val;
    }
    for (auto& line : lines)
    {
        size_t eq = line.find(" = ");
        if (eq == std::string::npos) continue;
        std::string keyLow = _Lower62(line.substr(0, eq));
        std::string val = line.substr(eq + 3);
        if ((keyLow.find("device") != std::string::npos || keyLow.find("platform") != std::string::npos || keyLow == "os") && !val.empty() && val.size() <= 28)
            return val;
    }
    return "";
}

static std::string _AdminSuffix62(Il2CppObject* player)
{
    Il2CppString* uidStr = *(Il2CppString**)((uintptr_t)player + 0x28); // Player.<UserId> backing
    std::string uid = uidStr ? to_string(uidStr) : std::string("?");
    std::string dev = _DeviceOfPlayer62(player);
    std::string suffix = " [";
    if (!dev.empty()) suffix += dev + " | ";
    suffix += "UID:" + uid + "]";
    return suffix;
}

static void _AdminSpoof_ProcessContent62(Il2CppObject* content, Il2CppArraySize* players)
{
    if (!content || !players || !players->vector) return;
    if (!g_mGetChildCount || !g_mGetChild || !g_mGetCompsInChildren || !g_mGetText || !g_mSetText || !Component_get_gameObject) return;
    if (!g_mGetChildCount->methodPointer || !g_mGetChild->methodPointer || !g_mGetCompsInChildren->methodPointer || !g_mGetText->methodPointer || !g_mSetText->methodPointer || !Component_get_gameObject->methodPointer) return; // [repack63] direct-call safety
    if (g_textTypeObj62 == NULL && Type_GetType != NULL && Type_GetType->methodPointer != NULL)
        g_textTypeObj62 = ((Il2CppObject* (*)(Il2CppObject*, void*))Type_GetType->methodPointer)((Il2CppObject*)API::il2cpp_string_new("UnityEngine.UI.Text, UnityEngine.UI"), NULL); // [repack63] direct call
    if (g_textTypeObj62 == NULL) return;

    Il2CppObject** pvec = (Il2CppObject**)players->vector;
    int childCount = ((int (*)(Il2CppObject*, void*))g_mGetChildCount->methodPointer)(content, NULL);
    if (childCount < 0 || childCount > 512) return;
    { static int s_stage62 = 0; if (s_stage62++ < 5) LOGI("[Fix42] AdminSpoof ProcessContent childCount=%d players=%llu", childCount, (unsigned long long)players->max_length); } // [repack63] stage log
    for (int i = 0; i < childCount; i++)
    {
        Il2CppObject* child = ((Il2CppObject* (*)(Il2CppObject*, int, void*))g_mGetChild->methodPointer)(content, i, NULL); // [repack63] direct call (int-arg invoke unsafe)
        if (!child) continue;
        Il2CppObject* go = ((Il2CppObject* (*)(Il2CppObject*, void*))Component_get_gameObject->methodPointer)(child, NULL); // [repack63] direct call
        if (!go) continue;
        Il2CppObject* arrObj = ((Il2CppObject* (*)(Il2CppObject*, Il2CppObject*, void*))g_mGetCompsInChildren->methodPointer)(go, g_textTypeObj62, NULL); // [repack63] direct call
        if (!arrObj) continue;
        Il2CppArraySize* texts = (Il2CppArraySize*)arrObj;
        if (texts->max_length > 1024) continue; // [repack63] sanity: not an array we expect
        Il2CppObject** tvec = (Il2CppObject**)texts->vector;
        for (size_t t = 0; t < texts->max_length; t++)
        {
            Il2CppObject* textObj = tvec[t];
            if (!textObj) continue;
            Il2CppString* cur = ((Il2CppString* (*)(Il2CppObject*, void*))g_mGetText->methodPointer)(textObj, NULL); // [repack63] direct call
            if (!cur) continue;
            std::string curStr = to_string(cur);
            if (curStr.find("UID:") != std::string::npos) continue; // already spoofed this rebuild
            // match the card text to a player: exact nick first, then substring
            Il2CppObject* matched = NULL;
            for (size_t p = 0; p < players->max_length && !matched; p++)
            {
                Il2CppObject* pl = pvec[p];
                if (!pl) continue;
                Il2CppString* nickPtr = *(Il2CppString**)((uintptr_t)pl + OFF_PhotonPlayer_NickName); // [repack63] null-guarded
                std::string nick = nickPtr ? to_string(nickPtr) : std::string();
                if (!nick.empty() && nick == curStr) matched = pl;
            }
            for (size_t p = 0; p < players->max_length && !matched; p++)
            {
                Il2CppObject* pl = pvec[p];
                if (!pl) continue;
                Il2CppString* nickPtr = *(Il2CppString**)((uintptr_t)pl + OFF_PhotonPlayer_NickName); // [repack63] null-guarded
                std::string nick = nickPtr ? to_string(nickPtr) : std::string();
                if (!nick.empty() && curStr.find(nick) != std::string::npos) matched = pl;
            }
            if (!matched) continue;
            std::string suffix = _AdminSuffix62(matched);
            ((Il2CppObject* (*)(Il2CppObject*, Il2CppObject*, void*))g_mSetText->methodPointer)(textObj, (Il2CppObject*)API::il2cpp_string_new((curStr + suffix).c_str()), NULL); // [repack63] direct call
            int n = g_adminCardsCounted++;
            if (n < 15) LOGI("[Fix42] AdminSpoof card: '%s' += '%s'", curStr.c_str(), suffix.c_str());
            break; // one name Text per card
        }
    }
}

void _PlayerListBuilder_Update(Il2CppObject* self, void* mi)
{
    if (!PlayerListBuilder_Update) return; // [repack63] orig-null guard
    PlayerListBuilder_Update(self, mi);
    if (!self || !Menu.Game.bAdminSpoof) return;
    if (PhotonNetwork_get_PlayerList == NULL) return;
    Il2CppArraySize* players = invoke<Il2CppArraySize*>(PhotonNetwork_get_PlayerList, NULL);
    if (!players || !players->vector) return;
    Il2CppObject* content48 = *(Il2CppObject**)((uintptr_t)self + 0x48);
    Il2CppObject* content50 = *(Il2CppObject**)((uintptr_t)self + 0x50);
    if (content48) _AdminSpoof_ProcessContent62(content48, players);
    if (content50 && content50 != content48) _AdminSpoof_ProcessContent62(content50, players);
}

// ---- No Chat CD (repack60): send chat RPC directly, bypassing the UI gate ----
static void _SendChatNoCD(const char* text)
{
    if (!text || !*text || !PhotonView_RPC)
    {
        LOGI("[Fix42] chat: empty text or RPC unresolved");
        return;
    }
    uintptr_t pn = s_PlayerNetworkLocalPlayer ? *(uintptr_t*)(s_PlayerNetworkLocalPlayer + OFF_BlPlayerSetup_PlayerNetwork) : 0;
    uintptr_t pv = pn ? *(uintptr_t*)(pn + OFF_PlayerNetwork_PhotonView) : 0;
    if (!pv)
    {
        LOGI("[Fix42] chat: no local PhotonView (not in room?)");
        return;
    }
    auto arr = (Il2CppArraySize*)API::il2cpp_array_new(Object_class, 1);
    ((Il2CppObject**)arr->vector)[0] = (Il2CppObject*)API::il2cpp_string_new(text);
    PhotonView_RPC(pv, API::il2cpp_string_new("MessageMainInfo"), 0, arr);
    LOGI("[Fix42] chat sent (no CD): %s", text);
}

// ---- [repack115] ext chat attacks: KickAllChat / AutoSpamChat ----
// 1.9.66 chat RPC is MessageMainInfo(string): send via a target player's
// PhotonView so the message appears to come from that player.
static void _OctoSendChatRPC115(uintptr_t pv115, const char *text115, int target115)
{
    if (!pv115 || pv115 < 0x100000000ULL || pv115 > 0x800000000000ULL || !text115 || !PhotonView_RPC) return; // [repack117] stale-setup guard
    auto arr115 = (Il2CppArraySize *)API::il2cpp_array_new(Object_class, 1);
    if (!arr115) return;
    ((Il2CppObject **)arr115->vector)[0] = (Il2CppObject *)API::il2cpp_string_new(text115);
    PhotonView_RPC(pv115, API::il2cpp_string_new("MessageMainInfo"), (Il2CppObject *)(uintptr_t)target115, arr115);
}
static uintptr_t _OctoPVOfSetup115(uintptr_t setup115)
{
    if (!setup115) return 0;
    uintptr_t pn115 = *(uintptr_t *)(setup115 + OFF_BlPlayerSetup_PlayerNetwork);
    return pn115 ? *(uintptr_t *)(pn115 + OFF_PlayerNetwork_PhotonView) : 0;
}
static void _OctoKickAll115()
{
    std::string inv115;
    inv115.reserve(1000 * 3);
    for (int i = 0; i < 1000; i++) inv115.append("\xE2\xA0\x80"); // U+2800 BRAILLE PATTERN BLANK x1000 (~3KB per op)
    int sent115 = 0, skipped115 = 0;
    uintptr_t localPV115 = _OctoPVOfSetup115(s_PlayerNetworkLocalPlayer);
    for (uintptr_t setup115 : s_PlayersList)
    {
        if (setup115 == s_PlayerNetworkLocalPlayer) { skipped115++; continue; } // [repack116] never kick self
        uintptr_t pv115 = _OctoPVOfSetup115(setup115);
        if (!pv115 || (localPV115 && pv115 == localPV115)) { skipped115++; continue; }
        uintptr_t owner115 = *(uintptr_t *)(pv115 + OFF_PhotonView_Owner);
        if (owner115 > 0x100000000ULL && owner115 < 0x800000000000ULL && *(bool *)(owner115 + OFF_PhotonPlayer_IsLocal)) { skipped115++; continue; } // [repack117]
        for (int part117 = 0; part117 < 7; part117++) // [repack117] 7x1000 chars: a single 21KB op crashed the SENDER
            _OctoSendChatRPC115(pv115, inv115.c_str(), 1); // RpcTarget.Others, as ext KickAllChat
        sent115++;
    }
    LOGI("[KickAll117] 7x1000 invisible sent to %d players (skipped self/null: %d)", sent115, skipped115);
}
static void _OctoSpamTick115()
{
    if (!Menu.Game.bSpamChat115 || !PhotonView_RPC) return;
    static auto s_last115 = std::chrono::steady_clock::now();
    auto now115 = std::chrono::steady_clock::now();
    if (std::chrono::duration<float>(now115 - s_last115).count() < Menu.Game.fSpamCD115) return;
    static uint32_t s_rot115 = 0;
    uintptr_t pv115 = 0;
    size_t n115 = s_PlayersList.size();
    if (n115 > 0) pv115 = _OctoPVOfSetup115(s_PlayersList[(s_rot115++) % n115]);
    if (!pv115) pv115 = _OctoPVOfSetup115(s_PlayerNetworkLocalPlayer); // solo room: spam as self
    if (!pv115) return;
    _OctoSendChatRPC115(pv115, "t.me/octohookv2", 0); // RpcTarget.All, as ext AutoSpamChat
    s_last115 = now115;
}

// [repack117] ext FovHack: while enabled keep Camera.fieldOfView at slider value;
// restore the captured original FOV when toggled off.
static void _OctoFovTick117()
{
    if (!libaddress) return;
    uintptr_t cam117 = ((uintptr_t (*)(void))(libaddress + RVA_Camera_get_main))();
    if (!cam117) return;
    auto getFov117 = (float (*)(uintptr_t, void *))(libaddress + RVA_Camera_get_fieldOfView);
    auto setFov117 = (void (*)(uintptr_t, float, void *))(libaddress + RVA_Camera_set_fieldOfView);
    static bool s_wasOn117 = false;
    static float s_origFov117 = 60.0f;
    if (Menu.Player.bFovHack)
    {
        if (!s_wasOn117) { s_origFov117 = getFov117(cam117, NULL); s_wasOn117 = true; LOGI("[FOV117] enable: orig=%.1f -> %.1f", s_origFov117, Menu.Player.fFov); }
        float cur117 = getFov117(cam117, NULL);
        if (cur117 != Menu.Player.fFov) setFov117(cam117, Menu.Player.fFov, NULL);
    }
    else if (s_wasOn117)
    {
        setFov117(cam117, s_origFov117, NULL);
        s_wasOn117 = false;
        LOGI("[FOV117] disable: restored %.1f", s_origFov117);
    }
}

// [repack118] FOV-fight killer: the game re-applies FOV=60 every frame AFTER our
// tick (camera shake when slider != 60). Intercept Camera.set_fieldOfView:
// while FOV Hack is on, every write (including the game's own 60) becomes ours.

// [repack119] Fly: move the local player along the camera forward
// (where you look, you fly). Applied in LateUpdate after physics.
static void _OctoFlyTick119()
{
    // [repack125] Free Fly: called EVERY frame from the per-frame local block
    // (was inside the 60-frame slow tick -> ~1Hz updates = the jerkiness).
    // Our own integrated position is authoritative: set every frame + rb
    // velocity zeroed, so gravity/physics cannot fight it. Joystick amount
    // is estimated from this frame's horizontal game movement vs the normal
    // walk step; flight direction is the full camera forward. Velocity is
    // smoothed (lerp), so start/stop do not jerk.
    static Vector3 s_pos125 = {0.0f, 0.0f, 0.0f};
    static Vector3 s_vel125 = {0.0f, 0.0f, 0.0f};
    static bool s_have125 = false;
    if (!Menu.Player.bFly) { s_have125 = false; s_vel125 = {0.0f, 0.0f, 0.0f}; return; }
    if (!libaddress || !s_PlayerNetworkLocalPlayer) return;
    if (!Component_get_transform || !Component_get_transform->methodPointer ||
        !Transform_get_position || !Transform_get_position->methodPointer ||
        !Transform_set_position || !Transform_set_position->methodPointer) return;
    uintptr_t tr125 = ((uintptr_t (*)(uintptr_t))(Component_get_transform->methodPointer))(s_PlayerNetworkLocalPlayer);
    if (!tr125) return;
    Vector3 cur125 = ((Vector3 (*)(uintptr_t))(Transform_get_position->methodPointer))(tr125);
    float dt125 = ((float (*)(void))(libaddress + RVA_Time_get_deltaTime))();
    if (dt125 <= 0.0f || dt125 > 0.25f) dt125 = 0.016f;
    if (!s_have125) { s_pos125 = cur125; s_vel125 = {0.0f, 0.0f, 0.0f}; s_have125 = true; return; }
    float dx125 = cur125.X - s_pos125.X;
    float dy125 = cur125.Y - s_pos125.Y;
    float dz125 = cur125.Z - s_pos125.Z;
    if (dx125 * dx125 + dy125 * dy125 + dz125 * dz125 > 2500.0f) { s_pos125 = cur125; s_vel125 = {0.0f, 0.0f, 0.0f}; return; } // respawn/teleport
    // [repack126] input from the REAL axes PCC itself uses
    // (CrossPlatformInputManager.GetAxisRaw @0x204082C, called by PCC @0x214B3E0).
    // Displacement-based estimation (r125) read air inertia as "stick held"
    // forever -> infinite flight after release. Axes are exactly 0 on release.
    float axA125 = ((float (*)(Il2CppString*, void*))(libaddress + RVA_CPM_GetAxisRaw))(API::il2cpp_string_new("Horizontal"), NULL);
    float ayA125 = ((float (*)(Il2CppString*, void*))(libaddress + RVA_CPM_GetAxisRaw))(API::il2cpp_string_new("Vertical"), NULL);
    float axB125 = ((float (*)(Il2CppString*, void*))(libaddress + RVA_Input_GetAxisRaw))(API::il2cpp_string_new("Horizontal"), NULL);
    float ayB125 = ((float (*)(Il2CppString*, void*))(libaddress + RVA_Input_GetAxisRaw))(API::il2cpp_string_new("Vertical"), NULL);
    float magA125 = sqrtf(axA125 * axA125 + ayA125 * ayA125);
    float magB125 = sqrtf(axB125 * axB125 + ayB125 * ayB125);
    float amt125 = magA125 > magB125 ? magA125 : magB125;
    if (amt125 > 1.0f) amt125 = 1.0f;
    if (amt125 < 0.08f) amt125 = 0.0f; // stick deadzone -> full stop in air
    if (amt125 == 0.0f)
    {
        // diagnostic (throttled): axes read 0 while game still moves us ->
        // axis names mismatch; displacement fallback intentionally NOT used
        // (that was the infinite-flight bug). First 10 occurrences only.
        float walkStep126 = (5.0f + Menu.Player.speed) * dt125;
        if (walkStep126 < 0.02f) walkStep126 = 0.02f;
        float dispAmt126 = sqrtf(dx125 * dx125 + dz125 * dz125) / walkStep126;
        if (dispAmt126 > 0.3f)
        {
            static std::atomic<int> s_axisMissLog126{0};
            int n126 = s_axisMissLog126.fetch_add(1);
            if (n126 < 10) LOGI("[FreeFly126] axes=0 but game moving disp=%.2f (axis name mismatch?)", dispAmt126);
        }
    }
    float desired125[3] = {0.0f, 0.0f, 0.0f};
    if (amt125 > 0.01f)
    {
        uintptr_t cam125 = ((uintptr_t (*)(void))(libaddress + RVA_Camera_get_main))();
        if (!cam125) return;
        uintptr_t camTr125 = ((uintptr_t (*)(uintptr_t))(Component_get_transform->methodPointer))(cam125);
        if (!camTr125) return;
        Vector3 fwd125 = ((Vector3 (*)(uintptr_t, void *))(libaddress + RVA_Transform_get_forward))(camTr125, NULL);
        float flen125 = sqrtf(fwd125.X * fwd125.X + fwd125.Y * fwd125.Y + fwd125.Z * fwd125.Z);
        if (flen125 < 0.001f) return;
        float sp125 = Menu.Player.fFlySpeed * amt125 / flen125;
        desired125[0] = fwd125.X * sp125;
        desired125[1] = fwd125.Y * sp125;
        desired125[2] = fwd125.Z * sp125;
    }
    float blend125 = dt125 * (amt125 > 0.0f ? 10.0f : 18.0f); // [repack126] brake faster than accel: stops promptly on release
    if (blend125 > 1.0f) blend125 = 1.0f;
    s_vel125.X += (desired125[0] - s_vel125.X) * blend125;
    s_vel125.Y += (desired125[1] - s_vel125.Y) * blend125;
    s_vel125.Z += (desired125[2] - s_vel125.Z) * blend125;
    s_pos125.X += s_vel125.X * dt125;
    s_pos125.Y += s_vel125.Y * dt125;
    s_pos125.Z += s_vel125.Z * dt125;
    ((void (*)(uintptr_t, Vector3))(Transform_set_position->methodPointer))(tr125, s_pos125);
    uintptr_t rb125 = *(uintptr_t*)((uintptr_t)s_PlayerNetworkLocalPlayer + OFF_PlayerNetwork_Rigidbody);
    if (rb125) ((void (*)(Il2CppObject*, Vector3))(libaddress + RVA_Rigidbody_set_velocity))((Il2CppObject*)rb125, Vector3{0.0f, 0.0f, 0.0f});
}

// [repack121] ext Device Spoof / platform changer: Photon player prop "f"
// holds the platform as Int16 (ext SetPlayerDevice: 0 Android, 1 IPhone,
// 2 Windows, 3 None) - this is the platform icon/id other players see for
// you in the room. Applied on the main thread (slow tick), only when the
// value changes or a new room is entered; UI never calls Photon directly.
static const char* _OctoPlatformName121(int v121) { return v121 == 1 ? "IPhone" : (v121 == 2 ? "Windows" : (v121 == 3 ? "None" : "Android")); }
static void _OctoPlatformTick121()
{
    if (!Menu.Game.bPlatformSpoof) return;
    if (!libaddress || !PhotonNetwork_get_LocalPlayer || !PhotonNetwork_get_CurrentRoom) return;
    Il2CppObject* room121 = invoke<Il2CppObject*>(PhotonNetwork_get_CurrentRoom, NULL);
    if (room121 == NULL) return; // not in a room yet
    static void* s_room121 = NULL;
    static int s_sent121 = -1;
    int want121 = Menu.Game.iPlatform121;
    if (want121 < 0) want121 = 0;
    if (want121 > 3) want121 = 3;
    if ((void*)room121 == s_room121 && want121 == s_sent121) return;
    Il2CppObject* lp121 = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
    if (lp121 == NULL || Int16 == NULL) return;
    Il2CppObject* ht121 = *(Il2CppObject**)((uintptr_t)lp121 + OFF_PhotonPlayer_CustomProperties);
    if (ht121 == NULL) return;
    int16_t dev121 = (int16_t)want121;
    invoke<Il2CppObject*>(Hashtable_set_Item, ht121, API::il2cpp_string_new("f"), API::il2cpp_value_box(Int16, &dev121));
    SetPlayerHashtable(lp121, ht121);
    s_room121 = (void*)room121;
    s_sent121 = want121;
    LOGI("[Platform121] platform set to %s (%d) in room %p", _OctoPlatformName121(want121), want121, (void*)room121);
}

// [repack122] device id changer: Photon player prop "a" := "t.me/octohookv2"
// (ext PNK_Start writes the device id there). Main-thread tick, deduped by
// room; the SystemInfo hook below feeds the same string to the game itself.
static void _OctoDeviceIdTick122()
{
    if (!Menu.Game.bDeviceIdSpoof) return;
    if (!libaddress || !PhotonNetwork_get_LocalPlayer || !PhotonNetwork_get_CurrentRoom) return;
    Il2CppObject* room122 = invoke<Il2CppObject*>(PhotonNetwork_get_CurrentRoom, NULL);
    if (room122 == NULL) return; // not in a room yet
    static void* s_room122 = NULL;
    if ((void*)room122 == s_room122) return;
    Il2CppObject* lp122 = invoke<Il2CppObject*>(PhotonNetwork_get_LocalPlayer, NULL);
    if (lp122 == NULL) return;
    Il2CppObject* ht122 = *(Il2CppObject**)((uintptr_t)lp122 + OFF_PhotonPlayer_CustomProperties);
    if (ht122 == NULL) return;
    invoke<Il2CppObject*>(Hashtable_set_Item, ht122, API::il2cpp_string_new("a"), API::il2cpp_string_new("t.me/octohookv2"));
    SetPlayerHashtable(lp122, ht122);
    s_room122 = (void*)room122;
    LOGI("[DeviceId122] device id prop \"a\" set to t.me/octohookv2 in room %p", (void*)room122);
}

static void (*g_orig_CameraSetFov118)(uintptr_t, float, void *);
static void _CameraSetFov118(uintptr_t cam118, float value118, void *mi118)
{
    float v118 = Menu.Player.bFovHack ? Menu.Player.fFov : value118;
    if (g_orig_CameraSetFov118) g_orig_CameraSetFov118(cam118, v118, mi118);
}

// ---- Admin Spoof (repack60): enumerate a player's custom properties ----
static const MethodInfo* g_htGetKeys = NULL;
static const MethodInfo* g_keysGetCount = NULL;
static const MethodInfo* g_keysCopyTo = NULL;
static bool g_htResolveTried = false;
static std::string _FmtPropVal(Il2CppObject* v)
{
    if (!v) return "<null>";
    void* k = *(void**)v;
    const char* kn = k ? *(const char**)((char*)k + 16) : "?";
    if (!kn) kn = "?";
    if (!strcmp(kn, "String"))
    {
        std::string s = to_string((Il2CppString*)v);
        if (s.size() > 48) s = s.substr(0, 48) + "...";
        return s;
    }
    if (!strcmp(kn, "Boolean")) return *(bool*)API::il2cpp_object_unbox(v) ? "true" : "false";
    if (!strcmp(kn, "Byte")) return std::to_string((int)*(uint8_t*)API::il2cpp_object_unbox(v));
    if (!strcmp(kn, "Int16")) return std::to_string((int)*(int16_t*)API::il2cpp_object_unbox(v));
    if (!strcmp(kn, "Int32")) return std::to_string(*(int32_t*)API::il2cpp_object_unbox(v));
    if (!strcmp(kn, "Int64")) return std::to_string(*(int64_t*)API::il2cpp_object_unbox(v));
    if (!strcmp(kn, "Single")) return std::to_string(*(float*)API::il2cpp_object_unbox(v));
    if (!strcmp(kn, "Double")) return std::to_string(*(double*)API::il2cpp_object_unbox(v));
    return std::string("<") + kn + ">";
}
static std::vector<std::string> _DumpPlayerProps(Il2CppObject* props)
{
    std::vector<std::string> out;
    if (!props) return out;
    if (!g_htResolveTried)
    {
        g_htResolveTried = true;
        g_htGetKeys = lib::il2cpp_find_method(Hashtable, "get_Keys", 0);
        LOGI("[Fix42] AdminSpoof Hashtable.get_Keys: %p", (void*)g_htGetKeys);
    }
    if (!g_htGetKeys) return out;
    if (!Hashtable_get_Item || !Hashtable_get_Item->methodPointer) return out; // [repack63]
    Il2CppObject* keys = invoke<Il2CppObject*>(g_htGetKeys, props);
    if (!keys) return out;
    Il2CppClass* kc = *(Il2CppClass**)keys;
    if (!g_keysGetCount) g_keysGetCount = lib::il2cpp_find_method(kc, "get_Count", 0);
    if (!g_keysCopyTo) g_keysCopyTo = lib::il2cpp_find_method(kc, "CopyTo", 2);
    if (!g_keysGetCount || !g_keysCopyTo)
    {
        LOGI("[Fix42] AdminSpoof keys methods unresolved: count=%p copy=%p kc=%p", (void*)g_keysGetCount, (void*)g_keysCopyTo, (void*)kc);
        return out;
    }
    if (!g_keysGetCount->methodPointer || !g_keysCopyTo->methodPointer) return out; // [repack63] direct-call safety
    int cnt = ((int (*)(Il2CppObject*, void*))g_keysGetCount->methodPointer)(keys, NULL);
    if (cnt <= 0) return out;
    if (cnt > 64) cnt = 64;
    // repack61: oversized buffer so CopyTo can never throw on a count race
    auto arr = (Il2CppArraySize*)API::il2cpp_array_new(Object_class, 64);
    ((Il2CppObject* (*)(Il2CppObject*, Il2CppObject*, int, void*))g_keysCopyTo->methodPointer)(keys, (Il2CppObject*)arr, 0, NULL); // [repack63] direct call (int-arg invoke unsafe)
    Il2CppObject** vec = (Il2CppObject**)arr->vector;
    for (int i = 0; i < cnt; i++)
    {
        Il2CppObject* key = vec[i];
        if (!key) continue;
        Il2CppObject* val = ((Il2CppObject* (*)(Il2CppObject*, Il2CppObject*, void*))Hashtable_get_Item->methodPointer)(props, key, NULL); // [repack63] direct call
        out.push_back(_FmtPropVal(key) + " = " + _FmtPropVal(val));
    }
    return out;
}

void (*bl_SitDownObject_LateUpdate)(uintptr_t);
void _bl_SitDownObject_LateUpdate(uintptr_t instance)
{
    bl_SitDownObject_LateUpdate(instance);

    if (!Menu.enemy.bLockPlayerInChair)
        return;

    if (ObscuredInt_ObscuredInt != NULL)
        ObscuredInt_ObscuredInt(instance + OFF_SitDown_ObscuredInt, 15);

    uintptr_t pvCache = *(uintptr_t*)(instance + OFF_PvCache);

    for (auto& player : s_PlayersList)
    {
        uintptr_t PlayerNetwork = *(uintptr_t*)(player + OFF_BlPlayerSetup_PlayerNetwork);

        uintptr_t PhotonView = *(uintptr_t*)(PlayerNetwork + OFF_PlayerNetwork_PhotonView);

        uintptr_t Owner = *(uintptr_t*)(PhotonView + OFF_PhotonView_Owner);

        int16_t actorNumber = static_cast<int16_t>(*(int*)((uintptr_t)Owner + OFF_PhotonPlayer_ActorNumber));

        auto arr = (Il2CppArraySize*)API::il2cpp_array_new(Object_class, 1);

        uint8_t ss = 0;

        Il2CppObject** parameters = (Il2CppObject**)arr->vector;
        parameters[0] = API::il2cpp_value_box(Int16, &actorNumber);

        PhotonView_RPC(pvCache, API::il2cpp_string_new("SitDownObject"), 0, arr);

        PhotonView_RPC(pvCache, API::il2cpp_string_new("ExitObject"), 0, arr);
    }
}

Il2CppString* (*SystemInfo_get_DeviceUniqueIdentifier)();
Il2CppString* _SystemInfo_get_DeviceUniqueIdentifier()
{
    // [repack122] toggle-gated device id spoof (ext SpoofDeviceID pattern):
    // on -> "t.me/octohookv2", off -> real id via the original getter.
    if (Menu.Game.bDeviceIdSpoof)
        return API::il2cpp_string_new("t.me/octohookv2");
    if (SystemInfo_get_DeviceUniqueIdentifier) return SystemInfo_get_DeviceUniqueIdentifier();
    return API::il2cpp_string_new("");
}

void (*bl_Shop_ChangeWeapon)(uintptr_t, List*, ObscuredInt*, int, uintptr_t, int); // 1.9.66: 2nd param is ref ObscuredInt
void _bl_Shop_ChangeWeapon(uintptr_t instance, List* shopItem, ObscuredInt* _currentItem, int LR, uintptr_t virtualCurrencyIM, uintptr_t _takecurrentItem)
{
    Il2CppObject** vector = (Il2CppObject**)shopItem->items->vector;
    for (size_t i=0;i<shopItem->size;i++)
    {
        Il2CppObject* bl_ItemBuyWeapon = vector[i];

        uintptr_t BaseData = *(uintptr_t*)((uintptr_t)bl_ItemBuyWeapon + OFF_WeaponItem_BaseData);
        if (!BaseData)
            continue;

        Il2CppString* nameItem = *(Il2CppString**)(BaseData + OFF_BaseData_NameItem);
        int itemID = *(int*)(BaseData + OFF_BaseData_ItemId);

        s_WeaponMap.emplace(to_string(nameItem).c_str(), itemID);
    }

    bl_Shop_ChangeWeapon(instance, shopItem, _currentItem, LR, virtualCurrencyIM, _takecurrentItem);
}

bool (*RaiseEvent)(uint8_t eventCode, Il2CppObject* eventContent, Il2CppObject* raiseEventOptions, SendOptions sendOptions);
bool _RaiseEvent(uint8_t eventCode, Il2CppObject* eventContent, Il2CppObject* raiseEventOptions, SendOptions sendOptions)
{
    /*
    if (strcmp(eventContent->klass->name, "Hashtable") == 0)
    {
        auto str = ((Il2CppString*(*)(Il2CppObject*))(Hashtable_ToString->methodPointer))(eventContent);

        LOGI("Code: %d: %s", (int)eventCode, to_string(str).c_str());
    }
    */

    if (s_TargetCrash != -1)
    {
        *(uint8_t*)((uintptr_t)raiseEventOptions + OFF_RaiseEventOptions_CachingOption) = 5;
        *(uint8_t*)((uintptr_t)raiseEventOptions + OFF_RaiseEventOptions_Receivers) = 0;

        std::vector<int> targets;
        if (s_TargetCrash != -2)
        {
            targets.push_back(s_TargetCrash);
        } else
        {
            Il2CppArraySize* players = invoke<Il2CppArraySize*>(PhotonNetwork_get_PlayerList, NULL);

            Il2CppObject** vector = (Il2CppObject**)players->vector;
            for (size_t i=0;i<players->max_length;i++)
            {
                Il2CppObject* player = vector[i];

                if (*(bool*)((uintptr_t)player + OFF_PhotonPlayer_IsLocal))
                    continue;

                int actorNumber = *(int*)((uintptr_t)player + OFF_PhotonPlayer_ActorNumber);

                targets.push_back(actorNumber);
            }
        }

        auto TargetActors = (Il2CppArraySize*)API::il2cpp_array_new(Int32, targets.size());
        int32_t* objs = (int32_t*)TargetActors->vector;

        for (size_t i=0;i<targets.size();i++)
            objs[i] = targets[i];

        *(Il2CppObject**)((uintptr_t)raiseEventOptions + OFF_RaiseEventOptions_TargetActors) = TargetActors;
    }

    return RaiseEvent(eventCode, eventContent, raiseEventOptions, sendOptions);
}

void (*bl_MainMenuUI_OnRoomListUpdate)(uintptr_t, List*);
void _bl_MainMenuUI_OnRoomListUpdate(uintptr_t instance, List* roomList)
{
    OctoRunPendingForceGuest("MainMenuRoomList"); // [repack68] main-thread auto pump (menu phase)
    _OctoTool152Tick(); // [cam154] runs in the main menu too
    _Rooms155Capture(roomList); // [cam155] keep the lobby snapshot
    if (!Menu.Game.bUnlockRoom)
        return bl_MainMenuUI_OnRoomListUpdate(instance, roomList);

    uintptr_t* vector = (uintptr_t*)roomList->items->vector;
    for (size_t i=0;i<roomList->size;i++)
    {
        uintptr_t info = vector[i];
        if (!info)
            continue;

        *(bool*)(info + OFF_RoomInfo_RemovedFromList) = false;
        *(bool*)(info + OFF_RoomInfo_IsOpen) = true;
        *(bool*)(info + OFF_RoomInfo_IsVisible) = true;

        Il2CppObject* customProperties = *(Il2CppObject**)(info + OFF_RoomInfo_CustomProperties);
        if (customProperties == nullptr)
            continue;

        invoke<Il2CppObject*>(Hashtable_set_Item, customProperties, API::il2cpp_string_new("p"), API::il2cpp_string_new(""));
    }

    bl_MainMenuUI_OnRoomListUpdate(instance, roomList);
}

void (*BaseManager_OnPlayerPropertiesUpdate)(uintptr_t, uintptr_t, uintptr_t);
void _BaseManager_OnPlayerPropertiesUpdate(uintptr_t instance, uintptr_t player, uintptr_t hashtable)
{
    Il2CppString* nickName = *(Il2CppString**)(player + OFF_PhotonPlayer_NickName);

    Il2CppString* s = NULL;
    if (Hashtable_ToString != NULL)
        s = ((Il2CppString*(*)(Il2CppObject*, const MethodInfo*))(Hashtable_ToString->methodPointer))((Il2CppObject*)hashtable, Hashtable_ToString);
    if (nickName != NULL && s != NULL)
    {
        LOGI("Player: %s Hashtable: %s", to_string(nickName).c_str(), to_string(s).c_str());
    }
    BaseManager_OnPlayerPropertiesUpdate(instance, player, hashtable);
}

void (*AirFunctions_OnCollisionEnter)(uintptr_t, uintptr_t);
void _AirFunctions_OnCollisionEnter(uintptr_t instance, uintptr_t collider)
{}

bool bCanCheck = false;

bool (*FireBazooka)(uintptr_t);
bool _FireBazooka(uintptr_t instance)
{
    bCanCheck = true;

    // *(int*)(instance + 0x8) = 1;

    bool retVal = FireBazooka(instance);
    retVal = FireBazooka(instance);

    *(int*)(instance + 0x8) = 0;

    LOGI("FireBazooka: return %s", retVal ? "true" : "false");

    bCanCheck = false;

    return retVal;
}

int (*HasKey)(Il2CppString* key, int value);
int _HasKey(Il2CppString* key, int value)
{
    int v = HasKey(key, value);
    auto str = to_string(key);
    if (str.find("TimeRPG") != std::string::npos)
        return v - 1;

    return v;
}

int (*ObscuredInt_op_Implicit)(ObscuredInt);
int _ObscuredInt_op_Implicit(ObscuredInt instance)
{
    int retVal = ObscuredInt_op_Implicit(instance);
    if (bCanCheck)
    {
        return 5;
    }
    return retVal;
}

bool (*CanShoot)(uintptr_t);
bool _CanShoot(uintptr_t)
{
    return false;
}


// v7 diagnostic: locate the Play Integrity / nonce flow that blocks loading.
// From the device log (Unity tag):
//   class "]]]][[]][[]]]][[[[[]]]]]]][[[[[[[][][[[[[][]]]]" : MoveNext()  (coroutine)
//       logs "Запрос nonce...", logs raw response {"nonce":"..."},
//       then logs error "Ответ сервера не содержит nonce." and stops.
//   class "][[]][[]][]][[[]][][[]]]][][[[]][[]][[[][][]]]" method "[[]][]]]][][]][[[[[]]]][]][]][]][][][][[][]][[]"
//       logs "StartIntegrity".
// We scan every class for: exact target names, fields named "nonce",
// methods containing "nonce"/"integrity". Dump RVAs for offline analysis.
static char ascii_lower_ch(char c) { return (c >= 'A' && c <= 'Z') ? (char)(c + 32) : c; }
static bool contains_ci(const char* hay, const char* needle_lower)
{
    if (!hay || !needle_lower) return false;
    size_t nl = strlen(needle_lower);
    for (const char* p = hay; *p; p++)
    {
        size_t i = 0;
        while (i < nl && p[i] && ascii_lower_ch(p[i]) == needle_lower[i]) i++;
        if (i == nl) return true;
    }
    return false;
}
static bool equals_ci(const char* a, const char* b_lower)
{
    if (!a || !b_lower) return false;
    while (*a && *b_lower)
    {
        if (ascii_lower_ch(*a) != *b_lower) return false;
        a++; b_lower++;
    }
    return *a == 0 && *b_lower == 0;
}


// ---- OctoHook dumper agent: dump DECRYPTED global-metadata from process memory ----
// The shipped global-metadata.dat is encrypted/obfuscated (no 0xFA1BB1AF magic);
// libil2cpp decrypts it at init, so the plaintext header exists only in RAM.
// Scan readable mappings for the magic + a plausible Il2CppGlobalMetadataHeader
// and write the buffer to the app-specific external files dir, where the PC
// tool (ssb2_dumper.exe) pulls it via adb and feeds it to Il2CppDumper together
// with libil2cpp.so pulled from the APK. Version-independent: no game offsets.
static bool OctoWriteDecryptedMetadata(const unsigned char* data, size_t len, std::string& outPath)
{
    const char* dir = "/sdcard/Android/data/com.SimpleSandbox2/files/OctoHook";
    // mkdir -p stepwise (no shell on Android process PATH assumptions)
    {
        std::string t;
        for (size_t i = 1; i <= strlen(dir); i++)
        {
            if (dir[i] == '/' || dir[i] == '\0')
            {
                t = std::string(dir, i);
                mkdir(t.c_str(), 0777);
            }
        }
    }
    outPath = std::string(dir) + "/global-metadata_decrypted.dat";
    FILE* f = fopen(outPath.c_str(), "wb");
    if (f == NULL)
    {
        // Fallback: app-private files dir (always writable by own process).
        outPath = "/data/data/com.SimpleSandbox2/files/global-metadata_decrypted.dat";
        f = fopen(outPath.c_str(), "wb");
        if (f == NULL)
            return false;
    }
    size_t written = fwrite(data, 1, len, f);
    fclose(f);
    return written == len;
}

static sigjmp_buf g_metaJmp;
static volatile bool g_metaGuardActive = false;
static void OctoMetaFaultHandler(int sig)
{
    if (g_metaGuardActive)
        siglongjmp(g_metaJmp, 1);
    signal(sig, SIG_DFL);
    raise(sig);
}

#ifndef REL_RELEASE // [repack74] metadata dumper excluded from release binary
static bool OctoDumpDecryptedMetadataScan(std::string& outPath)
{
    static const unsigned char magic[4] = { 0xAF, 0xB1, 0x1B, 0xFA }; // 0xFA1BB1AF LE
    FILE* maps = fopen("/proc/self/maps", "r");
    if (maps == NULL)
        return false;

    struct Range { uintptr_t start; uintptr_t end; bool anon; };
    std::vector<Range> ranges;
    char line[512];
    while (fgets(line, sizeof(line), maps) != NULL)
    {
        unsigned long long lo = 0, hi = 0;
        char perms[8] = {0};
        if (sscanf(line, "%llx-%llx %7s", &lo, &hi, perms) != 3)
            continue;
        if (perms[0] != 'r')
            continue;
        if (strstr(line, "[vdso]") || strstr(line, "[vsyscall]"))
            continue;
        if (strstr(line, "/dev/") != NULL) // device/GPU mappings can SIGBUS on read
            continue;
        uintptr_t sz = (uintptr_t)(hi - lo);
        if (sz == 0 || sz > (384ull << 20))
            continue;
        bool anon = strchr(line, '/') == NULL ||
                    strstr(line, "[heap]") != NULL || strstr(line, "[anon") != NULL;
        ranges.push_back({ (uintptr_t)lo, (uintptr_t)hi, anon });
    }
    fclose(maps);

    // Anonymous mappings first (decrypted metadata is a malloc/mmap buffer),
    // then file-backed ones.
    for (int pass = 0; pass < 2; pass++)
    {
        for (auto& r : ranges)
        {
            if (pass == 0 && !r.anon) continue;
            if (pass == 1 && r.anon) continue;
            size_t rangeLen = (size_t)(r.end - r.start);
            const unsigned char* base = (const unsigned char*)r.start;
            size_t off = 0;
            while (off + 512 <= rangeLen) // need at least a header's worth
            {
                const unsigned char* hit = (const unsigned char*)memmem(base + off, rangeLen - off, magic, 4);
                if (hit == NULL)
                    break;
                size_t hoff = (size_t)(hit - base);
                off = hoff + 4;
                if (hoff + 512 > rangeLen)
                    continue;
                const uint32_t* hdr = (const uint32_t*)hit;
                uint32_t version = hdr[1];
                if (version < 16 || version > 35)
                    continue;
                uint32_t firstOff = hdr[2]; // stringLiteralOffset: right after header
                if (firstOff < 100 || firstOff > 1024 || (firstOff % 4) != 0)
                    continue;
                // Total size = max(offset+size) over header section pairs (+8).
                uint64_t need = 0;
                bool sane = true;
                for (int i = 0; i < 40; i++)
                {
                    uint32_t o = hdr[2 + i * 2];
                    uint32_t sz2 = hdr[3 + i * 2];
                    if (o == 0 && sz2 == 0)
                        continue;
                    if (o < 8 || (uint64_t)o + sz2 > (512ull << 20))
                    {
                        // Past the real header pairs the bytes are heap data;
                        // stop instead of trusting garbage pairs.
                        if (i >= 20)
                            break;
                        sane = false;
                        break;
                    }
                    if ((uint64_t)o + sz2 > need)
                        need = (uint64_t)o + sz2;
                }
                if (!sane || need < (1ull << 20) || need > (256ull << 20))
                    continue;
                size_t dumpLen = (size_t)need + (1 << 20); // + slack for miscounted pairs
                if (dumpLen > rangeLen - hoff)
                    dumpLen = rangeLen - hoff;
                LOGI("[OctoHook] decrypted metadata found @%p version=%u need=%llu dumping=%zu anon=%d",
                     (void*)hit, version, (unsigned long long)need, dumpLen, (int)r.anon);
                if (OctoWriteDecryptedMetadata(hit, dumpLen, outPath))
                    return true;
                LOGI("[OctoHook] metadata write failed (path=%s)", outPath.c_str());
                return false;
            }
        }
    }
    return false;
}

// Fault-guarded wrapper: the scan reads process mappings that other threads
// may unmap concurrently; the guard turns any SIGSEGV/SIGBUS into a clean
// abort instead of a crash. Manual-only (menu button), never at startup.
static bool OctoDumpDecryptedMetadata(std::string& outPath)
{
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoMetaFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_metaGuardActive = true;
    bool ok = false;
    if (sigsetjmp(g_metaJmp, 1) == 0)
        ok = OctoDumpDecryptedMetadataScan(outPath);
    else
        LOGI("[OctoHook] metadata scan aborted by fault guard (concurrent unmap)");
    g_metaGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
    return ok;
}
#endif // REL_RELEASE metadata dump

#ifndef REL_RELEASE // [repack74] integrity-scan diagnostic excluded from release
static void DumpIntegrityScan(Il2CppRuntime* runtime)
{
    if (runtime == NULL || runtime->domain == NULL ||
        API::il2cpp_domain_get_assemblies == NULL || API::il2cpp_image_get_class == NULL ||
        API::il2cpp_class_get_methods == NULL || API::il2cpp_class_get_fields == NULL)
    {
        LOGE("[IntegrityScan] missing APIs, skipping");
        return;
    }
    const char* kCoroutineClass = "]]]][[]][[]]]][[[[[]]]]]]][[[[[[[][][[[[[][]]]]";
    const char* kStarterClass   = "][[]][[]][]][[[]][][[]]]][][[[]][[]][[[][][]]]";
    const char* kSendClass      = "]]]][[]][]][[[[]]][]][][]]][[[]]][]]]][[][]][[[";
    LOGI("[IntegrityScan] start");
    size_t asmCount = 0;
    const Il2CppAssembly** assemblies = API::il2cpp_domain_get_assemblies(runtime->domain, &asmCount);
    if (assemblies == NULL) { LOGE("[IntegrityScan] assemblies NULL"); return; }
    LOGI("[IntegrityScan] assemblies=%zu", asmCount);

    size_t totalClasses = 0;
    size_t bracketClasses = 0; // v8: names consisting only of '[' / ']'
    const char* bracketSamples[15] = {0};
    int bracketSampleCount = 0;

    // PASS A: fast direct-field scan (klass->name/namespaze, no API thunks).
    // Dump fields+methods inline ONLY for target/integrity-named classes.
    for (size_t a = 0; a < asmCount; a++)
    {
        const Il2CppAssembly* assembly = assemblies[a];
        if (assembly == NULL || assembly->image == NULL) continue;
        const Il2CppImage* image = assembly->image;
        const char* imageName = (image->name != NULL) ? image->name : "?";
        const bool gameImage = contains_ci(imageName, "assembly-csharp");
        size_t count = (size_t)image->typeCount;
        if (count > 300000) { LOGE("[IntegrityScan] skip image %s bogus typeCount=%zu", imageName, count); continue; }
        LOGI("[IntegrityScan] image[%zu] %s types=%zu game=%d", a, imageName, count, (int)gameImage);
        for (size_t i = 0; i < count; i++)
        {
            Il2CppClass* klass = (Il2CppClass*)API::il2cpp_image_get_class(image, (uint32_t)i);
            if (klass == NULL || (uintptr_t)klass < 0x10000) continue;
            totalClasses++;
            const char* cname = klass->name;
            if (cname == NULL) continue;
            if (gameImage)
            {
                size_t nl = strlen(cname);
                if (nl >= 10)
                {
                    bool allBr = true;
                    for (size_t k = 0; k < nl; k++) if (cname[k] != '[' && cname[k] != ']') { allBr = false; break; }
                    if (allBr)
                    {
                        bracketClasses++;
                        if (bracketSampleCount < 15) bracketSamples[bracketSampleCount++] = cname;
                    }
                }
            }
            bool isTarget = (strcmp(cname, kCoroutineClass) == 0 || strcmp(cname, kStarterClass) == 0 || strcmp(cname, kSendClass) == 0);
            bool nameHit = contains_ci(cname, "integrity") || contains_ci(cname, "nonce");
            if (!isTarget && !nameHit) continue;
            const char* cns = klass->namespaze ? klass->namespaze : "";
            LOGI("[IntegrityScan] CLASS %s ns=%s image=%s target=%d ptr=%p", cname, cns, imageName, (int)isTarget, (void*)klass);
            // dump all fields of hit classes
            {
                void* iter = NULL; FieldInfo* field;
                while ((field = API::il2cpp_class_get_fields(klass, &iter)) != NULL)
                {
                    if (field == NULL || field->name == NULL) continue;
                    LOGI("[IntegrityScan] FIELD class=%s field=%s off=%d tok=%u", cname, field->name, (int)field->offset, (unsigned)field->token);
                }
            }
            // dump all methods of hit classes (with RVA)
            {
                void* iter = NULL; const MethodInfo* method;
                while ((method = API::il2cpp_class_get_methods(klass, &iter)) != NULL)
                {
                    if (method == NULL || method->name == NULL) continue;
                    LOGI("[IntegrityScan] METHOD class=%s method=%s rva=0x%lx params=%u generic=%d tok=%u",
                         cname, method->name,
                         (unsigned long)((uintptr_t)method->methodPointer - runtime->address),
                         (unsigned)method->parameters_count, (int)method->is_generic, (unsigned)method->token);
                }
            }
            LOGI("[IntegrityScan] CLASSDONE %s", cname);
        }
    }
    LOGI("[IntegrityScan] passA done totalClasses=%zu", totalClasses);

    LOGI("[IntegrityScan] bracketClasses=%zu", bracketClasses);
    for (int s = 0; s < bracketSampleCount; s++)
        LOGI("[IntegrityScan] bracketSample=%s", bracketSamples[s]);

    LOGI("[IntegrityScan] done totalClasses=%zu", totalClasses);
}
#endif // REL_RELEASE DumpIntegrityScan


// ---- v8 diag hooks (file scope) ----
static bool (*g_orig_MoveNext15)(Il2CppObject*, void*);
static bool _DiagMoveNext15(Il2CppObject* thiz, void* mi)
{
    int state = thiz ? *(volatile int*)((char*)thiz + 16) : -99;
    void* op = thiz ? *(void**)((char*)thiz + 40) : NULL;
    const char* kn = "?";
    if (op != NULL && *(Il2CppClass**)op != NULL) { Il2CppClass* k = *(Il2CppClass**)op; if (k->name) kn = k->name; }
    LOGI("[Diag8] d15.MoveNext state=%d this=%p op=%p opClass=%s", state, thiz, op, kn);
    return g_orig_MoveNext15(thiz, mi);
}
static bool (*g_orig_MoveNext21)(Il2CppObject*, void*);
static bool _DiagMoveNext21(Il2CppObject* thiz, void* mi)
{
    int state = thiz ? *(volatile int*)((char*)thiz + 16) : -99;
    void* req = thiz ? *(void**)((char*)thiz + 40) : NULL;
    const char* kn = "?";
    if (req != NULL && *(Il2CppClass**)req != NULL) { Il2CppClass* k = *(Il2CppClass**)req; if (k->name) kn = k->name; }
    LOGI("[Diag8] d21.MoveNext state=%d this=%p req=%p reqClass=%s", state, thiz, req, kn);
    return g_orig_MoveNext21(thiz, mi);
}
static void (*g_orig_RITAStart)(Il2CppObject*, void*);
static void _DiagRITAStart(Il2CppObject* thiz, void* mi) { LOGI("[Diag8] RITA.Start this=%p", thiz); g_orig_RITAStart(thiz, mi); }
static Il2CppObject* (*g_orig_CoSSB2)(Il2CppObject*, void*);
static Il2CppObject* _DiagCoSSB2(Il2CppObject* thiz, void* mi) { LOGI("[Diag8] RITA.RequestIntegrityTokenCoSSB2 this=%p", thiz); return g_orig_CoSSB2(thiz, mi); }
static void (*g_orig_Send2)(Il2CppObject*, Il2CppString*, void*);
static void _DiagSend2(Il2CppObject* thiz, Il2CppString* s, void* mi) { LOGI("[Diag8] RITA.SendTokenToServer2 this=%p token=%s", thiz, s ? to_string(s).c_str() : "null"); g_orig_Send2(thiz, s, mi); }
static void (*g_orig_SendSrv)(Il2CppObject*, Il2CppString*, void*);
static void _DiagSendSrv(Il2CppObject* thiz, Il2CppString* s, void* mi) { LOGI("[Diag8] RITA.SendTokenToServer this=%p token=%s", thiz, s ? to_string(s).c_str() : "null"); g_orig_SendSrv(thiz, s, mi); }
static void (*g_orig_SendInteg)(Il2CppObject*, Il2CppString*, void*);
static void _DiagSendInteg(Il2CppObject* thiz, Il2CppString* s, void* mi) { LOGI("[Diag8] RITA.SendIntegrityTokenToServer this=%p token=%s", thiz, s ? to_string(s).c_str() : "null"); g_orig_SendInteg(thiz, s, mi); }


// ---- v8b fix: nonce injection + Debug.Log caller hunt ----
// d21.MoveNext state1: text = req.downloadHandler.text;
//   resp = JsonUtility.FromJson<Resp>(text)   @RVA 0x29CF6B8 (generic wrapper)
//   if (string.IsNullOrEmpty(resp.field@16)) goto error;   // tbz @0x227708C
//   else new IntegrityTokenRequest(resp.field@16) ...
// In the repacked build resp.field@16 stays empty, so we fill it from the
// JSON text ourselves right after FromJson returns.
static Il2CppObject* (*g_orig_FromJsonResp)(Il2CppString*, void*);
static Il2CppObject* _DiagFromJsonResp(Il2CppString* text, void* methodInfo)
{
    Il2CppObject* result = g_orig_FromJsonResp(text, methodInfo);
    if (result != NULL && text != NULL)
    {
        std::string js = to_string(text);
        size_t p = js.find("\"nonce\"");
        if (p != std::string::npos)
        {
            size_t colon = js.find(':', p);
            size_t q1 = (colon == std::string::npos) ? std::string::npos : js.find('"', colon);
            size_t q2 = (q1 == std::string::npos) ? std::string::npos : js.find('"', q1 + 1);
            if (q1 != std::string::npos && q2 != std::string::npos && q2 > q1 + 1)
            {
                std::string nonce = js.substr(q1 + 1, q2 - q1 - 1);
                void** field16 = (void**)((char*)result + 16);
                void* oldVal = *field16;
                Il2CppString* ns = API::il2cpp_string_new(nonce.c_str());
                typedef void (*WriteBarrierFn)(void**, void*);
                WriteBarrierFn wb = (WriteBarrierFn)(libaddress + _RelOff(0xC2B2AE3D260E4367ULL));
                *field16 = (void*)ns; // generated code stores first, barrier second
                wb(field16, (void*)ns);
                LOGI("[Fix] FromJsonResp injected nonce (len=%zu) result=%p oldField16=%p nowField16=%p", nonce.size(), result, oldVal, *field16);
            }
            else LOGE("[Fix] FromJsonResp nonce parse failed js=%.80s", js.c_str());
        }
    }
    return result;
}

struct FixBTData { void* ips[20]; int n; };
static _Unwind_Reason_Code _fixBT_CB(_Unwind_Context* ctx, void* arg)
{
    FixBTData* b = (FixBTData*)arg;
    if (b->n < 20) b->ips[b->n++] = (void*)_Unwind_GetIP(ctx);
    return (b->n >= 20) ? _URC_END_OF_STACK : _URC_NO_REASON;
}
static void _fixLogBacktrace(const char* tag, Il2CppObject* msgObj)
{
    if (msgObj == NULL || msgObj->klass == NULL || msgObj->klass->name == NULL) return;
    if (strcmp(msgObj->klass->name, "String") != 0) return;
    std::string msg = to_string((Il2CppString*)msgObj);
    if (msg.find("nonce") == std::string::npos && msg.find("respnces") == std::string::npos &&
        msg.find("StartIntegrity") == std::string::npos) return;
    LOGI("[FixDiag] %s msg=%s", tag, msg.c_str());
    FixBTData b; b.n = 0;
    _Unwind_Backtrace(&_fixBT_CB, &b);
    for (int i = 0; i < b.n; i++)
    {
        uintptr_t ip = (uintptr_t)b.ips[i];
        if (ip >= libaddress && ip < libaddress + _RelOff(0xC2B2AE3D21D4EB4FULL))
            LOGI("[FixDiag] %s frame%d rva=0x%lx", tag, i, (unsigned long)(ip - libaddress));
    }
}
static void (*g_orig_DebugLog)(Il2CppObject*, void*);
static void _DiagDebugLog(Il2CppObject* m, void* mi) { _fixLogBacktrace("Log", m); g_orig_DebugLog(m, mi); }
static void (*g_orig_DebugLogError)(Il2CppObject*, void*);
static void _DiagDebugLogError(Il2CppObject* m, void* mi) { _fixLogBacktrace("LogError", m); g_orig_DebugLogError(m, mi); }


// ---- v8c fix: ToJson key rewrite (integrity_token) ----
// Send-token body is built with JsonUtility.ToJson(wrapper); the wrapper
// field name is bracket-obfuscated, so JSON key comes out as brackets and
// the server replies {"error":"missing integrity_token"}. Rewrite the
// first JSON key to integrity_token when the value looks like a Play JWE.
static std::string g_lastIntegrityToken;
static Il2CppString* _FixToJsonString(Il2CppString* r)
{
    if (r == NULL) return r;
    std::string js = to_string(r);
    if (js.size() < 12 || js[0] != '{' || js.find("\"eyJ") == std::string::npos) return r;
    size_t q1 = js.find('"'); if (q1 == std::string::npos) return r;
    size_t q2 = js.find('"', q1 + 1); if (q2 == std::string::npos) return r;
    std::string key = js.substr(q1 + 1, q2 - q1 - 1);
    if (key == "integrity_token") return r;
    size_t colon = js.find(':', q2); if (colon == std::string::npos) return r;
    std::string fixed = "{\"integrity_token\":" + js.substr(colon + 1);
    { std::string v = js.substr(colon + 1); while (!v.empty() && (v.back()=='"' || v.back()=='}' || v.back()==' ' || v.back()==',')) v.pop_back(); size_t q=v.find('"'); if (q!=std::string::npos) v=v.substr(q+1); g_lastIntegrityToken = v; }
    LOGI("[Fix] ToJson rewrote key=%s -> integrity_token", key.c_str());
    return API::il2cpp_string_new(fixed.c_str());
}
static Il2CppString* (*g_orig_ToJson1)(Il2CppObject*, void*);
static Il2CppString* _FixToJson1(Il2CppObject* obj, void* mi) { return _FixToJsonString(g_orig_ToJson1(obj, mi)); }
static Il2CppString* (*g_orig_ToJson2)(Il2CppObject*, bool, void*);
static Il2CppString* _FixToJson2(Il2CppObject* obj, bool pretty, void* mi) { return _FixToJsonString(g_orig_ToJson2(obj, pretty, mi)); }


// ---- v8d fix: Resp2 (send-token response) verdict/message injection + branch patch ----
// Send MoveNext state1: resp2 = FromJson<Resp2>(text) @0x29C661C;
//   Log("Verdict: " + resp2.field16); Log("Message: " + resp2.field24);
//   if (resp2.field16.Equals(<literal>)) starterCallback(true) else starterCallback(false);
// Field names are bracket-obfuscated -> fields stay empty -> callback(false) -> stuck.
// Hook parse: fill field16 (verdict) / field24 (message) from JSON text.
// Also NOP the tbz @0x250EA14 so the success callback fires regardless.
static bool _FixJsonGetString(const std::string& js, const char* key, std::string& out)
{
    std::string pat = std::string("\"") + key + "\"";
    size_t p = js.find(pat);
    if (p == std::string::npos) return false;
    size_t colon = js.find(':', p + pat.size());
    if (colon == std::string::npos) return false;
    size_t v = colon + 1;
    while (v < js.size() && (js[v]==' ' || js[v]=='\t')) v++;
    if (v >= js.size()) return false;
    if (js[v] == '"') {
        size_t q2 = js.find('"', v + 1);
        if (q2 == std::string::npos || q2 <= v + 1) return false;
        out = js.substr(v + 1, q2 - v - 1);
        return true;
    }
    size_t e = js.find_first_of(",}", v);
    if (e == std::string::npos) e = js.size();
    out = js.substr(v, e - v);
    while (!out.empty() && out.back()==' ') out.pop_back();
    return !out.empty();
}
static void _FixWriteField16_24(Il2CppObject* obj, int off, Il2CppString* val)
{
    void** slot = (void**)((char*)obj + off);
    typedef void (*WriteBarrierFn)(void**, void*);
    WriteBarrierFn wb = (WriteBarrierFn)(libaddress + _RelOff(0xC2B2AE3D260E4367ULL));
    *slot = (void*)val;
    wb(slot, (void*)val);
}
static Il2CppObject* (*g_orig_FromJsonResp2)(Il2CppString*, void*);
static bool _FixKlassNameSane(const char* s)
{
    if (s == NULL) return false;
    uintptr_t p = (uintptr_t)s;
    if (p < 0x100000000ULL || p > 0x800000000000ULL) return false;
    unsigned char c0 = (unsigned char)s[0];
    if (!((c0 >= 'A' && c0 <= 'Z') || (c0 >= 'a' && c0 <= 'z') || c0 == '_' || c0 == '[')) return false;
    for (int i = 1; i < 160; i++)
    {
        unsigned char c = (unsigned char)s[i];
        if (c == 0) return true;
        if (c < 0x20 || c > 0x7E) return false;
    }
    return false;
}
static Il2CppObject* _DiagFromJsonResp2(Il2CppString* text, void* methodInfo)
{
    Il2CppObject* result = g_orig_FromJsonResp2(text, methodInfo);
    if (result != NULL && text != NULL)
    {
        // repack39: 0x29C661C is the SHARED FromJson<T> implementation. The MP
        // worker's Account getter (0x2007C34) parses Dictionary<string,string>
        // through the same RVA and enumerates it. Unconditional writes at
        // +16/+24/+32 corrupted Dictionary internals (buckets/entries/count)
        // -> MoveNext IndexOutOfRange (ssb2_log-15/16/17). Skip injection
        // for collection-typed results; genuine Resp2 model passes through.
        const char* rkn = "?";
        uintptr_t rkp = (uintptr_t)(*(Il2CppClass**)result);
        // [repack85] proper API for class name (raw +16 read failed the sane
        // check -> klass="?" in logs, disabling injection for genuine Resp2).
        if (rkp >= 0x100000000ULL && rkp <= 0x800000000000ULL && API::il2cpp_class_get_name != NULL)
        {
            const char* nm = API::il2cpp_class_get_name((Il2CppClass*)rkp);
            if (_FixKlassNameSane(nm)) rkn = nm;
        }
        bool isColl = strstr(rkn, "Dictionary") != NULL || strstr(rkn, "List") != NULL || strstr(rkn, "HashSet") != NULL || strstr(rkn, "Queue") != NULL || strstr(rkn, "Stack") != NULL;
        // repack41: shape gate — genuine Resp2 has STRING fields at +16/+24
        // (verdict/message); Dictionary has Entry[] arrays there. The name
        // gate alone failed in ssb2_log-19 (klass=? — Dictionary class not
        // yet set up, name NULL) and injection corrupted it again.
        // [repack85] shape = >=2 STRING instance fields (offsets >=16 incl.
        // header). Dictionary/List have none -> rejected. Genuine Resp2
        // (verdict/message/token) yields {16,24,32}; write via actual offsets.
        int shapeOff[3] = {-1, -1, -1};
        int nStr85 = 0;
        if (rkp >= 0x100000000ULL && rkp <= 0x800000000000ULL && API::il2cpp_class_get_fields != NULL)
        {
            void* fit = NULL;
            const FieldInfo* ff;
            int fgn = 0;
            while ((ff = API::il2cpp_class_get_fields((Il2CppClass*)rkp, &fit)) != NULL && ++fgn < 512)
            {
                if (ff->type == NULL) continue;
                uint32_t ftenum = (*(const uint32_t*)((const char*)ff->type + 8) >> 16) & 0xFF;
                if (ftenum == 0x0E && ff->offset >= 16 && nStr85 < 3)
                    shapeOff[nStr85++] = (int)ff->offset;
            }
        }
        bool shapeOk = (nStr85 >= 2);
        int verdictOff85 = shapeOk ? shapeOff[0] : 16;
        int messageOff85 = shapeOk ? shapeOff[1] : 24;
        int tokenOff85 = (shapeOk && nStr85 >= 3) ? shapeOff[2] : 32;
        bool doInject = !isColl && (shapeOk || rkn[0] != '?');
        std::string js = to_string(text);
        LOGI("[Fix] Resp2 json=%.300s klass=%s shape=%d%s", js.c_str(), rkn, shapeOk ? 1 : 0, doInject ? "" : " (skip inject)");
        if (doInject)
        {
            std::string verdict, message;
            const char* vkeys[] = {"verdict", "appRecognitionVerdict", "result", "status", "state"};
            for (size_t i = 0; i < sizeof(vkeys)/sizeof(vkeys[0]) && verdict.empty(); i++)
                _FixJsonGetString(js, vkeys[i], verdict);
            if (verdict.empty() && js.find("PLAY_RECOGNIZED") != std::string::npos) verdict = "PLAY_RECOGNIZED";
            if (verdict.empty()) verdict = "PLAY_RECOGNIZED"; // server already returned HTTP 200; local check only
            if (_FixJsonGetString(js, "message", message) || _FixJsonGetString(js, "error", message) || _FixJsonGetString(js, "msg", message))
                _FixWriteField16_24(result, messageOff85, API::il2cpp_string_new(message.c_str()));
            _FixWriteField16_24(result, verdictOff85, API::il2cpp_string_new(verdict.c_str()));
            std::string token;
            _FixJsonGetString(js, "token", token);
            if (token.empty() || token == "null") token = g_lastIntegrityToken;
            if (token.empty()) token = "modmenu-session-token";
            _FixWriteField16_24(result, tokenOff85, API::il2cpp_string_new(token.c_str()));
            LOGI("[Fix] Resp2 injected verdict=%s message=%s token=%.40s", verdict.c_str(), message.c_str(), token.c_str());
        }
    }
    return result;
}
static void _FixPatchInsn(uintptr_t rva, uint32_t insn, const char* tag)
{
    uintptr_t addr = libaddress + rva;
    uintptr_t page = addr & ~(uintptr_t)0xFFF;
    if (mprotect((void*)page, 0x1000, PROT_READ | PROT_WRITE | PROT_EXEC) != 0)
    {
        LOGE("[Fix] mprotect failed for %s @0x%lx errno=%d", tag, (unsigned long)rva, errno);
        return;
    }
    *(volatile uint32_t*)addr = insn;
    __builtin___clear_cache((char*)addr, (char*)addr + 4);
    mprotect((void*)page, 0x1000, PROT_READ | PROT_EXEC);
    LOGI("[Fix] patched %s @0x%lx = %08x", tag, (unsigned long)rva, insn);
}
static void _FixPatchInsnChecked(uintptr_t rva, uint32_t expect, uint32_t insn, const char* tag)
{
    uint32_t cur = *(volatile uint32_t*)(libaddress + rva);
    if (cur != expect)
    {
        LOGI("[Fix] SKIP patch %s @0x%lx cur=%08x expect=%08x", tag, (unsigned long)rva, cur, expect);
        return;
    }
    _FixPatchInsn(rva, insn, tag);
}

// ---- v8i fix: force MainMenu scene load if the boot loader never does it ----
static std::atomic<bool> g_rootcutDone{false};
static std::atomic<bool> g_sceneLoadSeen{false};
static std::atomic<bool> g_forceTried{false};
static std::atomic<uint64_t> g_rootcutTimeNs{0};
static uint64_t _FixNowNs()
{
    return (uint64_t)std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static void _FixForceMainMenuCheck()
{
    if (!g_rootcutDone.load() || g_sceneLoadSeen.load() || g_forceTried.load()) return;
    uint64_t t0 = g_rootcutTimeNs.load();
    if (t0 == 0) return;
    if (_FixNowNs() - t0 < 8000000000ULL) return; // 8s grace for the game's own loader
    g_forceTried = true;
    LOGI("[Fix] FORCE LoadScene(MainMenu): no scene load within 8s after ROOTCUT");
    Il2CppString* s = API::il2cpp_string_new("MainMenu");
    typedef void (*LoadSceneFn)(Il2CppString*, void*);
    ((LoadSceneFn)(libaddress + _RelOff(0xC2B2AE3D238183FFULL)))(s, NULL);
    LOGI("[Fix] FORCE LoadScene(MainMenu) returned");
}


// ---- v8e diag: downstream of send-token response ----
static std::string _FixSafeStr(Il2CppString* str)
{
    if (str == NULL) return "<null>";
    Il2CppClass* kls = *(Il2CppClass**)str;
    if (kls == NULL || kls->name == NULL || strcmp(kls->name, "String") != 0) return "<non-string>";
    int len = (int)*(int*)((char*)str + 16);
    if (len < 0 || len > 4096) return "<badlen>";
    return to_string(str);
}
static std::string _FixKlassName(void* obj)
{
    if (obj == NULL) return "<null>";
    Il2CppClass* kls = *(Il2CppClass**)obj;
    if (kls == NULL || kls->name == NULL) return "<noklass>";
    return kls->name;
}
static void (*g_orig_Report)(void*, bool, void*, void*);
static void _DiagReport(void* x0, bool ok, void* req, void* mi)
{
    LOGI("[Fix] Report enter x0=%p ok=%d req=%p", x0, (int)ok, req);
    g_orig_Report(x0, ok, req, mi);
    LOGI("[Fix] Report exit ok=%d", (int)ok);
}
static void (*g_orig_IfaceLog)(Il2CppString*, Il2CppString*, void*);
static void _DiagIfaceLog(Il2CppString* a, Il2CppString* b, void* mi)
{
    LOGI("[Fix] IfaceLog enter a=%.160s b=%.300s", _FixSafeStr(a).c_str(), _FixSafeStr(b).c_str());
    g_orig_IfaceLog(a, b, mi);
    LOGI("[Fix] IfaceLog exit");
}
static void (*g_orig_IfaceFlush)(void*);
static void _DiagIfaceFlush(void* mi)
{
    LOGI("[Fix] IfaceFlush enter");
    g_orig_IfaceFlush(mi);
    LOGI("[Fix] IfaceFlush exit");
}
static Il2CppString* g_photonTokenSaved42 = NULL; // repack46: handler token (50c)
static std::string g_photonTokenText42; // [repack71] owned copy of handler token text: raw Il2CppString* in our .bss is NOT a GC root, il2cpp collects+reuses it after idle -> garbage token on wire (cause12, ssb2_region_log)
static std::string g_photonTokenJwe42;              // repack46: startup JWE from UnityLog
static Il2CppString* g_photonTokenJweStr42 = NULL;
static bool g_authTryJwe42 = false;
// repack51: Photon token TTL ~1-7min (log-29: 60s OK, 412s cause12).
// Track age; refresh via saved PlayFab API args, abort stale connect,
// retry worker after fresh token handler.
static std::chrono::steady_clock::time_point g_tokenTime42{};
static std::chrono::steady_clock::time_point g_refreshStart42{};
static bool g_tokenRefreshInProgress42 = false;
static bool g_pendingRetry42 = false;
static bool g_tokenConsumed42 = false; // repack56: token already spent on a successful master connect (single-use JWE) -> next MP entry must refresh first
static bool g_wasConnected42 = false; // repack56: OnConnectedToMaster seen since last disconnect
static std::chrono::steady_clock::time_point g_connectAttemptStart42{}; // [repack69] real ConnectUsingSettings stamp (watchdog)
static bool g_connectAttemptActive42 = false; // [repack69] attempt in flight, no master/disconnect yet
static std::atomic<int> g_connectDiagCalls70{0}; // [repack70] ConnectUsingSettings diag entries (worker gate-exit detection)
static std::chrono::steady_clock::time_point g_leaveRoomTime42{}; // repack56: manual LeaveRoom stamp (Disconnect allowance window)
static void* g_savedPhotonTokenReq42 = NULL;
static void* g_savedPhotonTokenResCb42 = NULL;
static void* g_savedPhotonTokenErrCb42 = NULL;
static void* g_savedPhotonTokenCustom42 = NULL;
static void* g_savedPhotonTokenExtra42 = NULL;
static void* g_savedPhotonTokenMi42 = NULL;
static void* g_savedWorkerTh42 = NULL;
static void* g_savedWorkerMi42 = NULL;
static void (*g_orig_PlayFabGetPhotonToken)(void*, void*, void*, void*, void*, void*); // repack51 fwd (defined at diag below)
static void (*g_orig_DebugLogDirect)(Il2CppString*, void*);
static void _DiagDebugLogDirect(Il2CppString* msg, void* mi)
{
    LOGI("[Fix] UnityLog: %.200s", _FixSafeStr(msg).c_str());
    {
        // repack46: capture startup photon JWE ("Токен получен: eyJ...")
        std::string m = _FixSafeStr(msg);
        const char* needle = "Токен получен: ";
        const char* pos = strstr(m.c_str(), needle);
        if (pos != NULL)
        {
            std::string t = pos + strlen(needle);
            while (!t.empty() && (t.back() == ' ' || t.back() == '\n' || t.back() == '\r' || t.back() == '\t')) t.pop_back();
            if (t.size() > 20 && t.find('.') != std::string::npos)
            {
                g_photonTokenJwe42 = t;
                LOGI("[Fix] captured startup photon JWE len=%d head=%.40s", (int)t.size(), t.c_str());
            }
        }
    }
    g_orig_DebugLogDirect(msg, mi);
}
static bool (*g_orig_SendMoveNext)(Il2CppObject*, void*);
struct _ObsPair { uint64_t a; uint32_t b; };
static std::string g_starterClassName;
static void _FixDumpStarter(void* starter)
{
    static bool dumped = false;
    if (dumped || starter == NULL) return;
    dumped = true;
    Il2CppClass* kls = *(Il2CppClass**)starter;
    if (kls == NULL || kls->name == NULL) return;
    LOGI("[Fix] starterClass name=%s ns=%s", kls->name, kls->namespaze ? kls->namespaze : "");
    g_starterClassName = kls->name;
    void* iter = NULL; FieldInfo* field;
    while ((field = API::il2cpp_class_get_fields(kls, &iter)) != NULL)
    {
        if (field == NULL || field->name == NULL) continue;
        LOGI("[Fix] starter FIELD %s off=%d tok=%u", field->name, (int)field->offset, (unsigned)field->token);
    }
    void* iter2 = NULL; const MethodInfo* method;
    while ((method = API::il2cpp_class_get_methods(kls, &iter2)) != NULL)
    {
        if (method == NULL || method->name == NULL) continue;
        LOGI("[Fix] starter METHOD %s rva=0x%lx params=%u tok=%u", method->name,
             (unsigned long)((uintptr_t)method->methodPointer - (uintptr_t)libaddress),
             (unsigned)method->parameters_count, (unsigned)method->token);
    }
}
static bool _DiagSendMoveNext(Il2CppObject* th, void* mi)
{
    if (th == NULL) return g_orig_SendMoveNext(th, mi);
    int stateBefore = *(int*)((char*)th + 16);
    void* starter = *(void**)((char*)th + 40);
    // ROOT CUT: at state0 do NOT build HTTP request / do NOT call server.
    // Set starter integrity fields with the same setters the original success
    // path uses (Obscured pair @0x1ECE128, token wrapper @0x1ED4698) and
    // finish the coroutine. Server verdict is always false for re-signed APK.
    if (stateBefore == 0 && starter != NULL)
    {
        typedef _ObsPair (*ObsFn)(int, void*);
        ObsFn obs = (ObsFn)(libaddress + _RelOff(0xC2B2AE3D26380A67ULL));
        _ObsPair pr = obs(1, NULL);
        *(uint64_t*)((char*)starter + 48) = pr.a;
        *(uint32_t*)((char*)starter + 56) = pr.b;
        *(uint64_t*)((char*)starter + 60) = pr.a;
        *(uint32_t*)((char*)starter + 68) = pr.b;
        Il2CppString* tokStr = *(Il2CppString**)((char*)th + 32);
        if (tokStr == NULL && !g_lastIntegrityToken.empty())
            tokStr = API::il2cpp_string_new(g_lastIntegrityToken.c_str());
        if (tokStr == NULL)
            tokStr = API::il2cpp_string_new("modmenu-session-token");
        typedef void* (*WrapFn)(Il2CppString*);
        void* wrapped = ((WrapFn)(libaddress + _RelOff(0xC2B2AE3D2639ADD7ULL)))(tokStr);
        void** slot72 = (void**)((char*)starter + 72);
        *slot72 = wrapped;
        typedef void (*WriteBarrierFn)(void**, void*);
        ((WriteBarrierFn)(libaddress + _RelOff(0xC2B2AE3D260E4367ULL)))(slot72, wrapped);
        *(int*)((char*)th + 16) = -1;
        { typedef int (*DecFn)(uint64_t, uint32_t, void*);
          DecFn dec = (DecFn)(libaddress + _RelOff(0xC2B2AE3D26380ADFULL));
          int d48 = dec(*(uint64_t*)((char*)starter + 48), *(uint32_t*)((char*)starter + 56), NULL);
          int d60 = dec(*(uint64_t*)((char*)starter + 60), *(uint32_t*)((char*)starter + 68), NULL);
          typedef Il2CppString* (*UnwrapFn)(void*);
          Il2CppString* u72 = ((UnwrapFn)(libaddress + _RelOff(0xC2B2AE3D2639ADB3ULL)))(*(void**)((char*)starter + 72));
          LOGI("[Fix] ROOTCUT verify decrypt48=%d decrypt60=%d f32klass=%s f40klass=%s tok72=%.60s",
               d48, d60,
               _FixKlassName(*(void**)((char*)starter + 32)).c_str(),
               _FixKlassName(*(void**)((char*)starter + 40)).c_str(),
               _FixSafeStr(u72).c_str());
        }
        LOGI("[Fix] ROOTCUT send skipped (no server) starter=%p pair=%016llx/%08x q72=%p",
             starter, (unsigned long long)pr.a, pr.b, wrapped);
        _FixDumpStarter(starter);
        g_rootcutDone = true;
        g_rootcutTimeNs = _FixNowNs();
        LOGI("[Fix] ROOTCUT done, force-load timer started");
        OctoQueueForceGuest(); // [repack68] auto guest login: runs on main thread via acct-awake/menu pumps, no manual tap needed
        return false;
    }
    bool r = g_orig_SendMoveNext(th, mi);
    LOGI("[Fix] SendMoveNext stateBefore=%d ret=%d starter=%p", stateBefore, (int)r, starter);
    if (starter != NULL)
    {
        LOGI("[Fix] starter q48=%016llx q56=%016llx q64=%016llx q72=%p",
             (unsigned long long)*(uint64_t*)((char*)starter + 48),
             (unsigned long long)*(uint64_t*)((char*)starter + 56),
             (unsigned long long)*(uint64_t*)((char*)starter + 64),
             *(void**)((char*)starter + 72));
        _FixDumpStarter(starter);
    }
    return r;
}


// ---- v8f diag: starter flow tracing ----
static void* (*g_orig_StartCo)(void*, Il2CppString*, void*);
static Il2CppObject* (*g_orig_BootMethod)(void*, void*);
static Il2CppObject* _DiagBootMethod(void* th, void* mi);
static bool g_bootMethodHooked = false;
static std::string g_startCoDumpedKlass;
static void* _DiagStartCo(void* th, Il2CppString* name, void* mi)
{
    std::string nameStr = _FixSafeStr(name);
    LOGI("[Fix] StartCoroutine name=%.80s this=%p klass=%s", nameStr.c_str(), th, _FixKlassName(th).c_str());
    if (th != NULL)
    {
        Il2CppClass* kls = *(Il2CppClass**)th;
        if (kls != NULL && kls->name != NULL)
        {
            std::string kn = kls->name;
            if (kn != g_startCoDumpedKlass)
            {
                g_startCoDumpedKlass = kn;
                LOGI("[Fix] StartCoThisClass name=%s", kls->name);
                void* iter = NULL; FieldInfo* f;
                while ((f = API::il2cpp_class_get_fields(kls, &iter)) != NULL)
                {
                    if (f == NULL || f->name == NULL) continue;
                    LOGI("[Fix] sco FIELD %s off=%d tok=%u", f->name, (int)f->offset, (unsigned)f->token);
                }
                void* it2 = NULL; const MethodInfo* m;
                while ((m = API::il2cpp_class_get_methods(kls, &it2)) != NULL)
                {
                    if (m == NULL || m->name == NULL) continue;
                    LOGI("[Fix] sco METHOD %s rva=0x%lx params=%u", m->name,
                         (unsigned long)((uintptr_t)m->methodPointer - (uintptr_t)libaddress),
                         (unsigned)m->parameters_count);
                    if (!g_bootMethodHooked && strcmp(m->name, nameStr.c_str()) == 0 && m->methodPointer != NULL
                        && strcmp(nameStr.c_str(), "RequestIntegrityTokenCoSSB2") != 0)
                    {
                        g_bootMethodHooked = true;
                        DobbyHook((void*)m->methodPointer, (void*)&_DiagBootMethod, (void**)&g_orig_BootMethod);
                        LOGI("[Fix] BootMethod hooked name=%s orig=%p", m->name, g_orig_BootMethod);
                    }
                }
            }
        }
    }
    void* r = g_orig_StartCo(th, name, mi);
    LOGI("[Fix] StartCoroutine -> %p", r);
    return r;
}
static Il2CppObject* (*g_orig_Creator5D8)(void*, Il2CppString*, void*);
static Il2CppObject* _DiagCreator5D8(void* th, Il2CppString* arg, void* mi)
{
    LOGI("[Fix] CreatorD5D8 arg=%.60s", _FixSafeStr(arg).c_str());
    return g_orig_Creator5D8(th, arg, mi);
}
static Il2CppObject* (*g_orig_Creator688)(void*, Il2CppString*, void*);
static Il2CppObject* _DiagCreator688(void* th, Il2CppString* arg, void* mi)
{
    LOGI("[Fix] CreatorD688 arg=%.60s", _FixSafeStr(arg).c_str());
    return g_orig_Creator688(th, arg, mi);
}
static void _FixLogDecrypts(const char* tag, void* starter)
{
    if (starter == NULL) return;
    typedef int (*DecFn)(uint64_t, uint32_t, void*);
    DecFn dec = (DecFn)(libaddress + _RelOff(0xC2B2AE3D26380ADFULL));
    int d48 = dec(*(uint64_t*)((char*)starter + 48), *(uint32_t*)((char*)starter + 56), NULL);
    int d60 = dec(*(uint64_t*)((char*)starter + 60), *(uint32_t*)((char*)starter + 68), NULL);
    LOGI("[Fix] %s decrypt48=%d decrypt60=%d f72null=%d", tag, d48, d60, (int)(*(void**)((char*)starter + 72) == NULL));
}
static void (*g_orig_M410)(void*, void*);
static void _DiagM410(void* th, void* mi)
{
    LOGI("[Fix] M410 enter");
    _FixLogDecrypts("M410", th);
    g_orig_M410(th, mi);
    LOGI("[Fix] M410 exit");
}
static void (*g_orig_M4F4)(void*, void*);
static void _DiagM4F4(void* th, void* mi)
{
    LOGI("[Fix] M4F4 enter");
    _FixLogDecrypts("M4F4", th);
    g_orig_M4F4(th, mi);
    LOGI("[Fix] M4F4 exit");
}
static Il2CppString* (*g_orig_GetD768)(void*, void*);
static Il2CppString* _DiagGetD768(void* th, void* mi)
{
    Il2CppString* r = g_orig_GetD768(th, mi);
    static std::atomic<int> n{0};
    if (n.fetch_add(1) < 20) LOGI("[Fix] GetTokenD768 -> %.80s", _FixSafeStr(r).c_str());
    return r;
}
static Il2CppString* (*g_orig_GetDCD0)(void*, void*);
static Il2CppString* _DiagGetDCD0(void* th, void* mi)
{
    Il2CppString* r = g_orig_GetDCD0(th, mi);
    static std::atomic<int> n{0};
    if (n.fetch_add(1) < 20) LOGI("[Fix] GetTokenDCD0 -> %.80s", _FixSafeStr(r).c_str());
    return r;
}
static Il2CppString* (*g_orig_GetE050)(void*, void*);
static Il2CppString* _DiagGetE050(void* th, void* mi)
{
    Il2CppString* r = g_orig_GetE050(th, mi);
    static std::atomic<int> n{0};
    if (n.fetch_add(1) < 20) LOGI("[Fix] GetTokenE050 -> %.80s", _FixSafeStr(r).c_str());
    return r;
}

// ---- v8i fix: scene-load tracing + Photon connect tracing ----
static void (*g_orig_LoadSceneStr)(Il2CppString*, void*);
static void _DiagLoadSceneStr(Il2CppString* s, void* mi)
{
    g_sceneLoadSeen = true;
    LOGI("[Fix] LoadScene(str)=%s", _FixSafeStr(s).c_str());
    OctoMusicRecordScene(_FixSafeStr(s)); // [music127]
    g_orig_LoadSceneStr(s, mi);
}
static void (*g_orig_LoadSceneInt)(int, void*);
static void _DiagLoadSceneInt(int idx, void* mi)
{
    g_sceneLoadSeen = true;
    LOGI("[Fix] LoadScene(int)=%d", idx);
    g_orig_LoadSceneInt(idx, mi);
}
static void* (*g_orig_LoadSceneAsyncStr)(Il2CppString*, void*);
static void* _DiagLoadSceneAsyncStr(Il2CppString* s, void* mi)
{
    g_sceneLoadSeen = true;
    LOGI("[Fix] LoadSceneAsync(str)=%s", _FixSafeStr(s).c_str());
    OctoMusicRecordScene(_FixSafeStr(s)); // [music127]
    return g_orig_LoadSceneAsyncStr(s, mi);
}
static void (*g_orig_LoadLevelStr)(Il2CppString*, void*);
static void _DiagLoadLevelStr(Il2CppString* s, void* mi)
{
    g_sceneLoadSeen = true;
    LOGI("[Fix] PhotonLoadLevel(str)=%s", _FixSafeStr(s).c_str());
    OctoMusicRecordScene(_FixSafeStr(s)); // [music127]
    g_orig_LoadLevelStr(s, mi);
}
static void (*g_orig_LoadLevelInt)(int, void*);
static void _DiagLoadLevelInt(int idx, void* mi)
{
    g_sceneLoadSeen = true;
    LOGI("[Fix] PhotonLoadLevel(int)=%d", idx);
    g_orig_LoadLevelInt(idx, mi);
}
static void (*g_orig_ConnectToPhoton)(void*, void*);
static void _DiagConnectToPhoton(void* th, void* mi)
{
    LOGI("[Fix] ConnectToPhoton enter this=%p klass=%s", th, _FixKlassName(th).c_str());
    g_orig_ConnectToPhoton(th, mi);
    LOGI("[Fix] ConnectToPhoton exit");
}
static void _LogAuthValues42(void* av, const char* tag); // repack45 fwd
static void _FixAuthValues42(const char* tag); // repack46 fwd
static const MethodInfo* OctoFindMethodByNameOnly(Il2CppClass* kls, const char* mname); // repack47 fwd
static bool (*g_orig_ConnectUsingSettings)(void*);
static bool _DiagConnectUsingSettings(void* mi)
{
    g_stagePhotonConnect = true;
    g_connectDiagCalls70.fetch_add(1); // [repack70]
    { // repack51: stale-token refresh + abort/retry
        auto now42 = std::chrono::steady_clock::now();
        long long age42 = g_photonTokenSaved42 ? (long long)std::chrono::duration_cast<std::chrono::seconds>(now42 - g_tokenTime42).count() : -1;
        bool stale42 = (g_photonTokenText42.empty()) || (age42 > 110) || g_tokenConsumed42; // repack56: single-use token; [repack71] copy-based presence (raw ptr may dangle)
        // [repack69] already connected (e.g. lobby): real PUN would return
        // false anyway; do NOT start a refresh or queue a guest login here.
        bool isConn69 = ((bool (*)(void*))(libaddress + _RelOff(0xC2B2AE3D24164FCFULL)))(NULL); // PhotonNetwork.get_IsConnected
        if (isConn69)
        {
            LOGI("[Fix] ConnectUsingSettings while already connected (age=%llds consumed=%d) -> return false, no refresh", age42, (int)g_tokenConsumed42);
            return false;
        }
        if (g_tokenRefreshInProgress42 && std::chrono::duration_cast<std::chrono::seconds>(now42 - g_refreshStart42).count() > 20)
        {
            // [repack69] 8s was too short on slow networks: the fresh token
            // arrived after we proceeded with the burnt one and got rejected.
            // Keep g_pendingRetry42 armed so the token handler still retries.
            // [repack81] repack80's re-pump variant broke first MP entry on
            // device; restored repack73-proven proceed-with-token behavior.
            LOGI("[Fix] token refresh timed out (>20s), proceeding with existing token (retry stays armed)");
            g_tokenRefreshInProgress42 = false;
            stale42 = false;
        }
        if (stale42)
        {
            if (!g_tokenRefreshInProgress42 && g_savedPhotonTokenReq42 != NULL)
            {
                g_tokenRefreshInProgress42 = true;
                g_pendingRetry42 = true;
                g_refreshStart42 = now42;
                // [repack71] saved req/callbacks are unrooted C++ globals:
                // after idle GC collects them and the PlayFab call throws
                // "Must be logged in" on the dead request (ssb2_region_log).
                // Refresh by re-running the game's own guest login flow,
                // which creates fresh request/callbacks/token natively;
                // the token handler then retries the worker (pendingRetry).
                LOGI("[Fix] Photon token stale (age=%llds consumed=%d) -> re-login for fresh token, abort connect, will retry", age42, (int)g_tokenConsumed42);
                g_forceGuestBypass42 = true;
                OctoQueueForceGuest();
                OctoRunPendingForceGuest("TokenRefresh"); // main thread (inside worker): start login flow now
            }
            else if (g_savedPhotonTokenReq42 == NULL && !g_tokenRefreshInProgress42)
            {
                // [repack68] no PlayFab session/token request yet: queue the
                // auto guest login and arm the token-callback retry, so one
                // Play press connects by itself once login+token complete.
                LOGI("[Fix] Photon token stale (age=%llds) no session yet -> queue guest, abort connect, auto-retry after token", age42);
                OctoQueueForceGuest();
                g_pendingRetry42 = true;
            }
            else
            {
                // [repack69] refresh already in flight (or no API saved):
                // abort quietly. The token handler retries via
                // g_pendingRetry42. Queuing a guest login here (repack68)
                // restarted LoginProvider mid-refresh and raced the token.
                LOGI("[Fix] Photon token stale (age=%llds consumed=%d) refresh=%d savedReq=%p -> abort only, retry armed, NO guest queue", age42, (int)g_tokenConsumed42, (int)g_tokenRefreshInProgress42, g_savedPhotonTokenReq42);
            }
            return false;
        }
    }
    g_connectAttemptStart42 = std::chrono::steady_clock::now(); // [repack69] watchdog stamp
    g_connectAttemptActive42 = true;
    _LogAuthValues42(((void* (*)(void*))(libaddress + _RelOff(0xC2B2AE3D241643E3ULL)))(NULL), "atConnect"); // repack45: get_AuthValues
    _FixAuthValues42("atConnect"); // repack46
    bool r = g_orig_ConnectUsingSettings(mi);
    LOGI("[Fix] Photon ConnectUsingSettings -> %d", (int)r);
    return r;
}

// ---- repack42: Photon worker (0x20B53C0) gate diagnostics ----
// ssb2_log-20: worker passes dictionary enumeration cleanly (Resp2
// shape gate works) but exits silently before ConnectUsingSettings
// (photonConnect=0, no exception logged). Gates after enumeration:
// AppVersion = Concat4(this+28, x20, valA, valB) [or ConcatArray],
// then transform 0x2391C7C(AppVersion), IsNullOrEmpty must be false,
// then AppIdRealtime == literal(slot 0x4A8C5C8) before
// ConnectUsingSettings at 0x20B5EEC. Log all of them (return-addr
// filtered to the worker range) on the first entries only.
static std::atomic<int> g_workerDiagLog{0};
static std::atomic<int> g_workerGateLog{0};
static bool _InWorker42(void* ra)
{
    uintptr_t v = (uintptr_t)ra;
    return v >= libaddress + _RelOff(0xC2B2AE3D25DFB88FULL) && v <= libaddress + _RelOff(0xC2B2AE3D25DF8BDBULL);
}
static unsigned _WorkerOff42(void* ra) { return (unsigned)((uintptr_t)ra - (uintptr_t)libaddress); }
static std::string _FixStrSafe42(void* p)
{
    if (p == NULL) return "<null>";
    uintptr_t v = (uintptr_t)p;
    if (v < 0x100000000ULL || v > 0x800000000000ULL) return "<badptr>";
    int len = *(const int*)((const char*)p + 16);
    if (len < 0 || len > 8192) return "<badlen>";
    return to_string((Il2CppString*)p);
}
static void* _FixSlotStr42(uintptr_t off)
{
    // repack43: worker loads string as *(*(slot)) (ssb2_log-21: single
    // deref gave <badlen> for every literal; G0 read settings appId="a")
    void* v = *(void**)(libaddress + off);
    return (v != NULL) ? *(void**)v : NULL;
}
static void* _PhotonSettingsObj42()
{
    void* r = ((void* (*)(void*))(libaddress + _RelOff(0xC2B2AE3D24168093ULL)))(NULL);
    if (r == NULL) return NULL;
    return *(void**)((char*)r + 24);
}
static void _LogPhotonSettings42(const char* tag)
{
    void* so = _PhotonSettingsObj42();
    if (so == NULL) { LOGI("[Fix] Worker %s settings=<null>", tag); return; }
    LOGI("[Fix] Worker %s settings appId=[%s] appVer=[%s] f64=[%s]", tag,
        _FixStrSafe42(*(void**)((char*)so + 16)).c_str(),
        _FixStrSafe42(*(void**)((char*)so + 48)).c_str(),
        _FixStrSafe42(*(void**)((char*)so + 64)).c_str());
}
static void (*g_orig_PhotonWorker)(void*, void*);
static void _DiagPhotonWorker(void* th, void* mi)
{
    g_savedWorkerTh42 = th; g_savedWorkerMi42 = mi; // repack51: for refresh retry
    int n = g_workerDiagLog.fetch_add(1);
    { // [repack69] every worker entry (rare, user/auto driven)
        auto nowW = std::chrono::steady_clock::now();
        long long ageW = g_photonTokenSaved42 ? (long long)std::chrono::duration_cast<std::chrono::seconds>(nowW - g_tokenTime42).count() : -1;
        LOGI("[Fix] Worker enter #%d attempt=%d consumed=%d tokenAge=%llds refresh=%d retry=%d", n, (int)g_connectAttemptActive42, (int)g_tokenConsumed42, ageW, (int)g_tokenRefreshInProgress42, (int)g_pendingRetry42);
        _FixConnectWatchdog42("WorkerEnter"); // [repack69] stuck attempt -> recovery before this entry proceeds
        // [repack70] prefs "connect latch": worker gate Path2 =
        // HasKey(KEY) && GetBool(KEY,false), KEY = sf0 string behind slot
        // 0x4A89B18. A stale true latch persisted in PlayerPrefs makes the
        // worker early-return forever (region-change disconnect never
        // cleared it). Log + clear: at worker entry the game wants to
        // connect now, no attempt is legitimately in progress here.
        {
            void* p1_70 = *(void**)(libaddress + _RelOff(0xC2B2AE3D237C7057ULL));
            Il2CppString* key70 = p1_70 ? *(Il2CppString**)p1_70 : NULL;
            if (key70 != NULL)
            {
                bool has70 = ((bool (*)(Il2CppString*, void*))(libaddress + _RelOff(0xC2B2AE3D2638718BULL)))(key70, NULL);
                bool gb70 = ((bool (*)(Il2CppString*, bool, void*))(libaddress + _RelOff(0xC2B2AE3D26385973ULL)))(key70, false, NULL);
                LOGI("[Fix] Worker #%d f28=[%s] f38=[%s] latchKey=[%s] hasKey=%d getBool=%d", n,
                     _FixStrSafe42(th ? *(void**)((char*)th + 40) : NULL).c_str(),
                     _FixStrSafe42(th ? *(void**)((char*)th + 56) : NULL).c_str(),
                     _FixStrSafe42(key70).c_str(), (int)has70, (int)gb70);
                if (gb70)
                {
                    ((void (*)(Il2CppString*, void*))(libaddress + _RelOff(0xC2B2AE3D2387422FULL)))(key70, NULL); // PlayerPrefs.DeleteKey
                    LOGI("[Fix] Worker #%d stale connect latch CLEARED (DeleteKey)", n);
                }
            }
        }
        if (!OctoPlayFabLoggedIn()) OctoQueueForceGuest(); // [repack70] dead session -> re-login at next main-thread pump
    }
    if (n < 3)
    {
        LOGI("[Fix] Worker enter #%d this=%p f28=[%s] f30=[%s] f38=[%s]", n, th,
            _FixStrSafe42(*(void**)((char*)th + 40)).c_str(),
            _FixStrSafe42(*(void**)((char*)th + 48)).c_str(),
            _FixStrSafe42(*(void**)((char*)th + 56)).c_str());
        LOGI("[Fix] Worker literals slot1104=[%s] slot1480=[%s] slot1472=[%s] slot1376=[%s] slot1584=[%s]",
            _FixStrSafe42(_FixSlotStr42(0x4A82450)).c_str(), _FixStrSafe42(_FixSlotStr42(0x4A8C5C8)).c_str(),
            _FixStrSafe42(_FixSlotStr42(0x4A8C5C0)).c_str(), _FixStrSafe42(_FixSlotStr42(0x4A8C560)).c_str(),
            _FixStrSafe42(_FixSlotStr42(0x4A83630)).c_str());
        LOGI("[Fix] Worker literals slot2728=[%s] slot1888=[%s] slot928=[%s] slot1464=[%s] slot1456=[%s] slot2112=[%s]",
            _FixStrSafe42(_FixSlotStr42(0x4A84AA8)).c_str(), _FixStrSafe42(_FixSlotStr42(0x4A83760)).c_str(),
            _FixStrSafe42(_FixSlotStr42(0x4A883A0)).c_str(), _FixStrSafe42(_FixSlotStr42(0x4A8C5B8)).c_str(),
            _FixStrSafe42(_FixSlotStr42(0x4A8C5B0)).c_str(), _FixStrSafe42(_FixSlotStr42(0x4A80840)).c_str());
        _LogPhotonSettings42("enter");
    }
    int callsBefore70 = g_connectDiagCalls70.load(); // [repack70] gate-exit detection
    g_orig_PhotonWorker(th, mi);
    if (g_connectDiagCalls70.load() == callsBefore70)
        LOGI("[Fix] Worker #%d exit WITHOUT ConnectUsingSettings (gate early-exit)", n);
    if (n < 3)
    {
        LOGI("[Fix] Worker exit #%d f38=[%s]", n, _FixStrSafe42(*(void**)((char*)th + 56)).c_str());
        _LogPhotonSettings42("exit");
    }
}
// [repack70] ChangeServer diagnostics: region switch applies new region
// string, disconnects (auto-reconnect flag field79=1) when connected.
static void (*g_orig_ChangeServer70)(void*, int, void*);
static void _DiagChangeServer70(void* th, int arg, void* mi)
{
    bool ic70 = ((bool (*)(void*))(libaddress + _RelOff(0xC2B2AE3D24164FCFULL)))(NULL); // get_IsConnected
    LOGI("[Fix] ChangeServer enter this=%p arg=%d f38=[%s] f78=%d f79=%d isConn=%d", th, arg,
         _FixStrSafe42(th ? *(void**)((char*)th + 56) : NULL).c_str(),
         th ? (int)*(uint8_t*)((char*)th + 120) : -1,
         th ? (int)*(uint8_t*)((char*)th + 121) : -1, (int)ic70);
    g_orig_ChangeServer70(th, arg, mi);
    LOGI("[Fix] ChangeServer exit f38=[%s] f78=%d f79=%d isConn=%d", th ? _FixStrSafe42(*(void**)((char*)th + 56)).c_str() : "<null>",
         th ? (int)*(uint8_t*)((char*)th + 120) : -1,
         th ? (int)*(uint8_t*)((char*)th + 121) : -1,
         (int)((bool (*)(void*))(libaddress + _RelOff(0xC2B2AE3D24164FCFULL)))(NULL));
}
// [repack70] worker early-exit gates (logged only when called from worker):
//  A: Account.method_0x2008E04 instance bool (sf0 of slot1968 holder)
//  B: prefs.HasKey(key) static        (slot2840 sf0 string)
//  C: prefs.GetBool(key, def) static  (slot2840 sf0 string)
static bool (*g_orig_HolderGateA70)(void*, void*);
static bool _DiagHolderGateA70(void* th, void* mi)
{
    bool r = g_orig_HolderGateA70(th, mi);
    void* ra = __builtin_return_address(0);
    if (_InWorker42(ra))
        LOGI("[Fix] Worker sf0GateA(0x2008E04) ret=+%x -> %d (1=early-exit branch)", _WorkerOff42(ra), (int)r);
    return r;
}

// ---- [repack112] ext-style InApp/VIP/Admin spoof over ObscuredPrefs keys ----
// Faithful port of ext CheckKey(): 1 = owned/white, 2 = denied/black,
// 3 = zero-int special (fire-rate cooldown timers). Keys harvested from
// global-metadata.dat literals; unknown keys logged once ([InApp112]).
static int _OctoInAppCheckKey112(Il2CppString* keyMono)
{
    if (keyMono == NULL) return 0;
    std::string key = _FixStrSafe42(keyMono);
    if (key.empty() || key[0] == '<') return 0;
    if (Menu.Weapon.bFireRate && (key == "TimeRPG" || key == "TimeFireFlare" ||
        key == "FireGrenadeRPC" || key == "FirePoint"))
        return 3;
    static const char* s_whiteBase[] = {"Moderator1", "YouTuber1", "Tester1", "Ads_Block"};
    static const char* s_blackBase[] = {"BANNED", "AaA"};
    static const char* s_admKeys[] = {"Moderator", "Moderatorrr", "Tester", "Tester_Account", "YouTuber", "GaTu"};
    // [repack112] in-app product ids mined from the game's metadata literals
    static const char* s_inapp[] = {
        "weapon_pack_water", "weapon_pack_rekt",
        "start_pack", "start_pack_4ulok", "start_pack_fel9", "start_pack_kafik", "start_pack_neon1",
        "starter_pack_new_player", "main_menu_starter",
    };
    for (const char* w : s_whiteBase) if (key == w) return 1;
    if (Menu.Game.bInAppSpoof) for (const char* k : s_inapp) if (key == k) return 1;
    // [repack113] Vip_Forever/Vip_Account/vip_account intentionally NOT spoofed:
    // "owned" hides the VIP offer in the shop (user report: "vip пропал").
    // VIP badge/nametag is driven by Photon prop "s" (Vip account toggle).
    for (const char* k : s_admKeys) if (key == k) return Menu.Game.bAdminSpoof ? 1 : 2;
    for (const char* b : s_blackBase) if (key == b) return 2;
    static std::set<std::string> s_seen112;
    static std::mutex s_seenMutex112;
    {
        std::lock_guard<std::mutex> lock(s_seenMutex112);
        if (s_seen112.size() < 600 && s_seen112.insert(key).second)
            LOGI("[InApp112] unknown ObscuredPrefs key=[%s] -> orig", key.c_str());
    }
    return 0;
}
static bool (*g_orig_HolderGateB70)(Il2CppString*, void*);
static bool _DiagHolderGateB70(Il2CppString* key, void* mi)
{
    int c112 = _OctoInAppCheckKey112(key); // [repack112] ext OPHasKey
    if (c112 == 1) return true;
    if (c112 == 2) return false;
    bool r = g_orig_HolderGateB70(key, mi);
    void* ra = __builtin_return_address(0);
    if (_InWorker42(ra))
        LOGI("[Fix] Worker latchHasKey(0x1EC9AC4) ret=+%x key=[%s] -> %d", _WorkerOff42(ra), _FixStrSafe42(key).c_str(), (int)r);
    return r;
}
static bool (*g_orig_HolderGateC70)(Il2CppString*, bool, void*);
static bool _DiagHolderGateC70(Il2CppString* key, bool def, void* mi)
{
    int c112 = _OctoInAppCheckKey112(key); // [repack112] ext OPGetBool
    if (c112 == 1) return true;
    if (c112 == 2) return def;
    if (c112 == 3) return false;
    bool r = g_orig_HolderGateC70(key, def, mi);
    void* ra = __builtin_return_address(0);
    if (_InWorker42(ra))
        LOGI("[Fix] Worker latchGetBool(0x1ECB23C) ret=+%x key=[%s] def=%d -> %d", _WorkerOff42(ra), _FixStrSafe42(key).c_str(), (int)def, (int)r);
    return r;
}
// [repack112] ext OPGetInt: ObscuredPrefs.GetInt @0x1EC9DB4
static int (*g_orig_OPGetInt112)(Il2CppString*, int, void*);
static int _OPGetInt112(Il2CppString* key, int def, void* mi)
{
    int c112 = _OctoInAppCheckKey112(key);
    if (c112 == 1) return 1;
    if (c112 == 2) return def;
    if (c112 == 3) return 0;
    return g_orig_OPGetInt112 ? g_orig_OPGetInt112(key, def, mi) : def;
}
static void (*g_orig_MMainStart72)(void*, void*);
static void _DiagMainMenuStart72(void* th, void* mi)
{
    g_orig_MMainStart72(th, mi);
    // [repack73] account UI restore after room->menu: a fresh Account
    // instance has no CombinedInfo payload (field+40) because OnStart
    // returns early while the PlayFab session is alive, so orig Start
    // leaves PlayFabID text empty / connect icon off. Transplant the
    // payload from the previous instance and refresh SetPlayFabConnect.
    void* inst73 = OctoReadAccountInstanceStatic();
    if (inst73 != NULL && !_Acct73_IsFakeNull(inst73) && _Acct73_PayloadOf(inst73) == NULL &&
        g_acctPayloadSrc73 != NULL && g_acctPayloadSrc73 != inst73 && _Acct73_PayloadOf(g_acctPayloadSrc73) != NULL)
    {
        _Acct73_Transplant(inst73, g_acctPayloadSrc73);
        ((void (*)(void*, void*))(libaddress + _RelOff(0xC2B2AE3D262A1D33ULL)))(th, NULL); // MainMenuUI.SetPlayFabConnect
        LOGI("[Fix42] Acct73 menu-start: payload restored into %p + SetPlayFabConnect refreshed", inst73);
    }
    if (inst73 != NULL && _Acct73_PayloadOf(inst73) != NULL)
        g_acctPayloadSrc73 = inst73;
}
static void* (*g_orig_StrConcat4_42)(void*, void*, void*, void*, void*);
static void* _DiagStrConcat4_42(void* a, void* b, void* c, void* d, void* mi)
{
    void* ra = __builtin_return_address(0);
    void* r = g_orig_StrConcat4_42(a, b, c, d, mi);
    if (_InWorker42(ra) && g_workerGateLog.fetch_add(1) < 60)
        LOGI("[Fix] Worker Concat4 ret=+%x a=[%s] b=[%s] c=[%s] d=[%s] -> [%s]", _WorkerOff42(ra),
            _FixStrSafe42(a).c_str(), _FixStrSafe42(b).c_str(), _FixStrSafe42(c).c_str(), _FixStrSafe42(d).c_str(), _FixStrSafe42(r).c_str());
    return r;
}
static void* (*g_orig_StrConcatArr_42)(void*, void*);
static void* _DiagStrConcatArr_42(void* arr, void* mi)
{
    void* ra = __builtin_return_address(0);
    void* r = g_orig_StrConcatArr_42(arr, mi);
    if (_InWorker42(ra) && g_workerGateLog.fetch_add(1) < 60)
    {
        std::string elems;
        if (arr != NULL)
        {
            int alen = *(const int*)((const char*)arr + 24);
            for (int i = 0; i < alen && i < 6; i++)
            {
                elems += " [";
                elems += _FixStrSafe42(*(void**)((char*)arr + 32 + i * 8));
                elems += "]";
            }
        }
        LOGI("[Fix] Worker ConcatArr ret=+%x elems=%s -> [%s]", _WorkerOff42(ra), elems.c_str(), _FixStrSafe42(r).c_str());
    }
    return r;
}
static void* (*g_orig_StrTransform_42)(void*, void*);
static void* _DiagStrTransform_42(void* a, void* mi)
{
    void* ra = __builtin_return_address(0);
    void* r = g_orig_StrTransform_42(a, mi);
    if (_InWorker42(ra))
    {
        std::string inS = _FixStrSafe42(a);
        std::string outS = _FixStrSafe42(r);
        if ((r == NULL || outS.empty()) && !inS.empty() && inS[0] != '<')
        {
            // repack43: transform is a UTF8 roundtrip (GetBytes -> checked
            // memcpy -> GetString) but the checked copy returns 0 in the
            // modded process (ssb2_log-21: "211.0.10" -> "") and the worker
            // exits at IsNullOrEmpty. Identity is the legit semantics.
            if (g_workerGateLog.fetch_add(1) < 60)
                LOGI("[Fix] Worker Transform BYPASS ret=+%x in=[%s] (orig out empty)", _WorkerOff42(ra), inS.c_str());
            return a;
        }
        if (g_workerGateLog.fetch_add(1) < 60)
            LOGI("[Fix] Worker Transform ret=+%x in=[%s] -> [%s]", _WorkerOff42(ra), inS.c_str(), outS.c_str());
    }
    return r;
}
static bool (*g_orig_IsNullOrEmpty_42)(void*, void*);
static bool _DiagIsNullOrEmpty_42(void* a, void* mi)
{
    void* ra = __builtin_return_address(0);
    bool r = g_orig_IsNullOrEmpty_42(a, mi);
    if (_InWorker42(ra) && g_workerGateLog.fetch_add(1) < 60)
        LOGI("[Fix] Worker IsNullOrEmpty ret=+%x a=[%s] -> %d", _WorkerOff42(ra), _FixStrSafe42(a).c_str(), r ? 1 : 0);
    return r;
}
static bool (*g_orig_StrOpEq_42)(void*, void*, void*);
static bool _DiagStrOpEq_42(void* a, void* b, void* mi)
{
    void* ra = __builtin_return_address(0);
    bool r = g_orig_StrOpEq_42(a, b, mi);
    if (_InWorker42(ra) && g_workerGateLog.fetch_add(1) < 60)
        LOGI("[Fix] Worker OpEq ret=+%x a=[%s] b=[%s] -> %d", _WorkerOff42(ra), _FixStrSafe42(a).c_str(), _FixStrSafe42(b).c_str(), r ? 1 : 0);
    // repack43: AppIdRealtime gate at 0x20B5E50 — settings appId is the
    // slot1104 literal ("a" in ssb2_log-21); if it does not match the
    // slot1480 literal the worker returns silently before
    // ConnectUsingSettings. Force pass (logged); next gates/log lines
    // will show the real literals.
    if (_InWorker42(ra) && _WorkerOff42(ra) == 0x20B5E50 && !r)
    {
        if (g_workerGateLog.fetch_add(1) < 60)
            LOGI("[Fix] Worker OpEq AppId gate BYPASS ret=+%x a=[%s] b=[%s]", _WorkerOff42(ra), _FixStrSafe42(a).c_str(), _FixStrSafe42(b).c_str());
        return true;
    }
    return r;
}
// ---- repack45: AuthenticationValues logging ----
// ssb2_log-23: OnDisconnected cause=12 (CustomAuthenticationFailed).
// Log exactly what the game puts into AuthenticationValues (set_AuthValues
// 0x3C2A934) and what is present at ConnectUsingSettings time.
// Fields (dump): authType byte @+0x10, AuthGetParameters @+0x18,
// AuthPostData @+0x20, Token(object) @+0x28, UserId @+0x30.
static void _LogAuthValues42(void* av, const char* tag)
{
    if (av == NULL) { LOGI("[Fix] %s AuthValues=<null>", tag); return; }
    char* b = (char*)av;
    LOGI("[Fix] %s AuthValues=%p klass=%s authType=%d getParams=[%s] token=[%s] userId=[%s] postDataKlass=%s",
        tag, av, _FixKlassName(av).c_str(),
        (int)*(const uint8_t*)(b + 0x10),
        _FixStrSafe42(*(void**)(b + 0x18)).c_str(),
        _FixStrSafe42(*(void**)(b + 0x28)).c_str(),
        _FixStrSafe42(*(void**)(b + 0x30)).c_str(),
        _FixKlassName(*(void**)(b + 0x20)).c_str());
}
static void (*g_orig_SetAuthValues42)(void*, void*);
static void _DiagSetAuthValues42(void* val, void* mi)
{
    _LogAuthValues42(val, "set_AuthValues");
    g_orig_SetAuthValues42(val, mi);
}

// repack46: ssb2_log-24 atConnect AuthValues: token=<null> authType=255
// userId=correct. The handler's virtual calls never set Token/AuthType
// in our flow -> Photon server CustomAuthenticationFailed. Patch:
// Token = handler token (or startup JWE after a failure with it),
// AuthType = Custom (0). Called at handler exit and at connect time.
static void _FixAuthValues42(const char* tag)
{
    void* av = ((void* (*)(void*))(libaddress + _RelOff(0xC2B2AE3D241643E3ULL)))(NULL); // get_AuthValues
    if (av == NULL) { LOGI("[Fix] %s fix: AuthValues null", tag); return; }
    // [repack71] NEVER reuse g_photonTokenSaved42 / g_photonTokenJweStr42 raw
    // pointers: unrooted in our .bss, GC collects+reuses the objects after
    // idle (ssb2_region_log: token became "I2.Loc.LocalizeTarget_...").
    // Build a FRESH string from the owned std::string copies; the local
    // keeps it stack-rooted for the AddAuthParameter invokes below.
    Il2CppString* tokStr = NULL;
    const char* src = "none";
    const std::string* tokText42 = NULL;
    if (g_authTryJwe42 && !g_photonTokenJwe42.empty())
    {
        tokText42 = &g_photonTokenJwe42;
        src = "startupJWE";
    }
    else if (!g_photonTokenText42.empty())
    {
        tokText42 = &g_photonTokenText42;
        src = "handler50copy";
    }
    if (tokText42 != NULL && API::il2cpp_string_new != NULL)
        tokStr = API::il2cpp_string_new(tokText42->c_str());
    char* b = (char*)av;
    // repack49: ROOT CAUSE (OpAuthenticate @0x3C129D0 disasm): if
    // AuthValues.Token (+0x28) != null, the client sends ONLY
    // dict[221]=Token (Photon-JWT path) and ignores UserId /
    // AuthGetParameters / AuthPostData. Our repack46-48 Token patch
    // poisoned the wire: server got a raw PlayFab token instead of
    // "username=..&token=..&ver=.." and rejected (cause 12, log-27).
    // Vanilla handler leaves Token null. Keep it NULL; credentials go
    // exclusively into AuthGetParameters below.
    *(void**)(b + 0x28) = NULL; // Token must stay null
    ((void (*)(void*, void*))(libaddress + _RelOff(0xC2B2AE3D260E4367ULL)))(b + 0x28, NULL); // write barrier
    // repack50: vanilla parity. Template builder @0x222A0B0 (record1013
    // MonoBehaviour method) creates the holder AV with authType=0
    // (strb wzr [x20,#16]), Adds template params, handler then Updates
    // them. OpAuthenticate @0x3C129D0 sends dict[217]=authType only when
    // !=255. Repack49 (authType=255, no 217) still rejected, log-28.
    *(uint8_t*)(b + 0x10) = 0; // repack50: builder parity (was 255)
    // repack50 diag (once): builder literal placeholder values +
    // holder gate byte (sf+0 of slot2608 class).
    {
        static bool litDone50 = false;
        if (!litDone50)
        {
            litDone50 = true;
            void* hkls = *(void**)*(void**)(libaddress + _RelOff(0xC2B2AE3D237C717FULL));
            void* hsf = hkls ? *(void**)((char*)hkls + 184) : NULL;
            int gate = hsf ? (int)*(uint8_t*)hsf : -1;
            LOGI("[Fix] %s builder literals lit3264=[%s] lit960=[%s] lit416=[%s] holderGateByte=%d", tag,
                _FixStrSafe42(_FixSlotStr42(0x4A89CC0)).c_str(),
                _FixStrSafe42(_FixSlotStr42(0x4A8E3C0)).c_str(),
                _FixStrSafe42(_FixSlotStr42(0x4A921A0)).c_str(), gate);
        }
    }
    // repack47: handler's (key,value) virtual calls left AuthPostData null
    // (ssb2_log-25 postDataKlass=<null>) -> populate via AddAuthParameter
    // with the handler's own keys: slot3208->PlayFabId, slot3192->token,
    // slot3200->app version (Application.get_version @0x44F73F8).
    {
        static const MethodInfo* addM = NULL;
        static bool addTried = false;
        if (!addTried)
        {
            addTried = true;
            Il2CppDomain* dom47 = (API::il2cpp_domain_get != NULL) ? API::il2cpp_domain_get() : NULL;
            Il2CppClass* avKls = (dom47 != NULL) ? lib::il2cpp_find_class(dom47, "Photon.Realtime", "AuthenticationValues") : NULL;
            addM = (avKls != NULL) ? OctoFindMethodByNameOnly(avKls, "AddAuthParameter") : NULL;
            LOGI("[Fix] %s AddAuthParameter resolve kls=%p method=%p", tag, (void*)avKls, (const void*)addM);
        }
        if (addM != NULL && API::il2cpp_runtime_invoke != NULL)
        {
            // repack48: AddAuthParameter APPENDS to AuthGetParameters;
            // handler+connect double patch doubled the params in
            // ssb2_log-26 (username=..&token=..&ver=..&username=..) and
            // the server rejected both tokens. Reset to a single clean set.
            *(void**)(b + 0x18) = NULL; // AuthGetParameters
            ((void (*)(void*, void*))(libaddress + _RelOff(0xC2B2AE3D260E4367ULL)))(b + 0x18, NULL);
            void* k1 = *(void**)*(void**)(libaddress + _RelOff(0xC2B2AE3D237C77C7ULL)); // slot3208
            void* k2 = *(void**)*(void**)(libaddress + _RelOff(0xC2B2AE3D237C7737ULL)); // slot3192
            void* k3 = *(void**)*(void**)(libaddress + _RelOff(0xC2B2AE3D237C77CFULL)); // slot3200
            void* uid = *(void**)(b + 0x30);
            if (uid == NULL) uid = k1;
            void* ver = ((void* (*)(void*))(libaddress + _RelOff(0xC2B2AE3D239B98B7ULL)))(NULL);
            LOGI("[Fix] %s AddAuthParameter keys k1=[%s] k2=[%s] k3=[%s] ver=[%s]", tag,
                _FixStrSafe42(k1).c_str(), _FixStrSafe42(k2).c_str(), _FixStrSafe42(k3).c_str(), _FixStrSafe42(ver).c_str());
            void* prm[2];
            Il2CppException* ee = NULL;
            prm[0] = k1; prm[1] = uid;
            API::il2cpp_runtime_invoke(addM, (Il2CppObject*)av, prm, &ee);
            LOGI("[Fix] %s AddAuthParameter(k1,uid) raised=%d", tag, ee ? 1 : 0);
            ee = NULL;
            if (tokStr != NULL)
            {
                prm[0] = k2; prm[1] = tokStr;
                API::il2cpp_runtime_invoke(addM, (Il2CppObject*)av, prm, &ee);
                LOGI("[Fix] %s AddAuthParameter(k2,tok) raised=%d", tag, ee ? 1 : 0);
            }
            else LOGI("[Fix] %s AddAuthParameter(k2,tok) SKIPPED tokStr null", tag);
            ee = NULL;
            prm[0] = k3; prm[1] = ver;
            API::il2cpp_runtime_invoke(addM, (Il2CppObject*)av, prm, &ee);
            LOGI("[Fix] %s AddAuthParameter(k3,ver) raised=%d", tag, ee ? 1 : 0);
        }
    }
    LOGI("[Fix] %s AuthValues patched tokenSrc=%s tok=%p tokenField=cleared", tag, src, (void*)tokStr);
    _LogAuthValues42(av, "patched");
}

// ---- repack44: Photon callback diagnostics (kick-to-menu cause) ----
// ssb2_log-22: ConnectUsingSettings fires (real AppId GUID) and returns
// 1, but the client is disconnected again before the next MP press
// (worker runs again, ConnectUsingSettings returns 1 again). Log the
// callbacks + DisconnectCause and who calls PhotonNetwork.Disconnect.
static const char* _DisconnectCauseName42(int c)
{
    switch (c)
    {
        case 0: return "None";
        case 1: return "ExceptionOnConnect";
        case 2: return "DnsExceptionOnConnect";
        case 3: return "ServerAddressInvalid";
        case 4: return "Exception";
        case 5: return "SendException";
        case 6: return "ReceiveException";
        case 7: return "ServerTimeout";
        case 8: return "ClientTimeout";
        case 9: return "DisconnectByServerLogic";
        case 10: return "DisconnectByServerReasonUnknown";
        case 11: return "InvalidAuthentication";
        case 12: return "CustomAuthenticationFailed";
        case 13: return "AuthenticationTicketExpired";
        case 14: return "MaxCcuReached";
        case 15: return "InvalidRegion";
        case 16: return "OperationNotAllowedInCurrentState";
        case 17: return "DisconnectByClientLogic";
        case 18: return "DisconnectByOperationLimit";
        case 19: return "DisconnectByDisconnectMessage";
        case 20: return "ApplicationQuit";
        default: return "?";
    }
}
static void (*g_orig_OnConnMaster42)(void*, void*);
static void _DiagOnConnMaster42(void* th, void* mi)
{
    g_wasConnected42 = true; g_tokenConsumed42 = true; // repack56: auth succeeded -> this token is burnt
    g_connectAttemptActive42 = false; // [repack69] watchdog disarm
    LOGI("[Fix] Photon OnConnectedToMaster enter this=%p f28=[%s] f30=[%s] f38=[%s]", th,
        _FixStrSafe42(*(void**)((char*)th + 40)).c_str(),
        _FixStrSafe42(*(void**)((char*)th + 48)).c_str(),
        _FixStrSafe42(*(void**)((char*)th + 56)).c_str());
    g_orig_OnConnMaster42(th, mi);
    LOGI("[Fix] Photon OnConnectedToMaster exit");
}
static void (*g_orig_OnDisconnected42)(void*, int, void*);
static void _DiagOnDisconnected42(void* th, int cause, void* mi)
{
    LOGI("[Fix] Photon OnDisconnected cause=%d (%s) this=%p", cause, _DisconnectCauseName42(cause), th);
    g_connectAttemptActive42 = false; // [repack69] watchdog disarm
    if (cause == 12) // repack51: JWE never valid (log-25..29); mark token stale -> refresh on next MP press
    {
        g_authTryJwe42 = false;
        g_tokenTime42 = std::chrono::steady_clock::time_point{};
        LOGI("[Fix] CustomAuthenticationFailed -> token marked stale; next MP press will refresh token");
    }
    if (g_wasConnected42) // repack56: a real session just ended (manual menu exit) -> token is spent
    {
        g_tokenConsumed42 = true;
        g_wasConnected42 = false;
        LOGI("[Fix] session ended -> token marked consumed; next MP entry will refresh");
    }
    g_orig_OnDisconnected42(th, cause, mi);
    LOGI("[Fix] Photon OnDisconnected handler exit");
}
static void (*g_orig_OnJoinedLobby42)(void*, void*);
static void _DiagOnJoinedLobby42(void* th, void* mi)
{
    LOGI("[Fix] Photon OnJoinedLobby enter this=%p", th);
    g_orig_OnJoinedLobby42(th, mi);
    LOGI("[Fix] Photon OnJoinedLobby exit");
}
static bool (*g_orig_LeaveRoom42)(bool, void*);
static bool _DiagLeaveRoom42(bool arg0, void* mi)
{
    g_leaveRoomTime42 = std::chrono::steady_clock::now(); // repack56: manual leave intent
    LOGI("[Fix] PhotonNetwork.LeaveRoom(arg0=%d) -> allow next Disconnect", (int)arg0);
    return g_orig_LeaveRoom42(arg0, mi);
}
static void (*g_orig_PhotonDisconnect42)(void*);
static void _DiagPhotonDisconnect42(void* mi)
{
    void* ra = __builtin_return_address(0);
    unsigned ret = _WorkerOff42(ra);
    LOGI("[Fix] PhotonNetwork.Disconnect called ret=+%x", ret);
    // repack53: Anti-Kick v2 - block Disconnect from non-manual callers
    // (validation/kick paths). Manual leave sites pass through:
    // BL-scan callers of Disconnect @0x3C2E4F8 (+4) and log-29 observed.
    static const unsigned manualRets[] = {0x216542cu, 0x2136db4u, 0x26bac1cu, 0x25a2c6cu, 0x20970a8u, 0x20b4bc8u, 0x3c43198u, 0x4555320u, 0x3c0dd14u};
    bool manual = false;
    for (unsigned m : manualRets) if (ret == m) { manual = true; break; }
    // repack56: manual exits to menu must really disconnect, otherwise the
    // Photon client stays ConnectedToMaster/InLobby and MP re-entry shows
    // an empty server list. Allow when LeaveRoom was just called, or when
    // we are not in a room (validation/kick disconnects happen in-room).
    if (!manual)
    {
        long long sinceLeave56 = (long long)std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - g_leaveRoomTime42).count();
        if (sinceLeave56 >= 0 && sinceLeave56 < 15) { manual = true; LOGI("[Fix] Disconnect allowed: recent LeaveRoom (%llds ago)", sinceLeave56); }
    }
    if (!manual && PhotonNetwork_get_InRoom != NULL)
    {
        Il2CppObject* inRoom56 = invoke<Il2CppObject*>(PhotonNetwork_get_InRoom, NULL);
        bool bInRoom56 = inRoom56 ? *(bool *)(API::il2cpp_object_unbox(inRoom56)) : false;
        if (!bInRoom56) { manual = true; LOGI("[Fix] Disconnect allowed: not in room (menu/lobby exit)"); }
    }
    if (Menu.Game.bAntiKicked && !manual)
    {
        static std::atomic<int> blk{0};
        int n = blk.fetch_add(1);
        if (n < 20) LOGI("[Fix] AntiKick BLOCKED Disconnect ret=+%x (#%d)", ret, n);
        return;
    }
    g_orig_PhotonDisconnect42(mi);
}
// [repack69] stuck-connect watchdog: a real ConnectUsingSettings attempt
// that produced neither OnConnectedToMaster nor OnDisconnected for >20s
// leaves the "connecting to server" panel forever (no callback will ever
// hide it). Force Disconnect -> game's OnDisconnected shows the menu
// panel again, token is marked consumed so the next press refreshes it.
static void _FixConnectWatchdog42(const char* where)
{
    if (!g_connectAttemptActive42) return;
    long long el69 = (long long)std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - g_connectAttemptStart42).count();
    if (el69 < 20) return;
    g_connectAttemptActive42 = false;
    LOGI("[Fix] connect watchdog (%s): attempt stuck %llds, no master/disconnect -> force Disconnect, next press refreshes token", where, el69);
    g_tokenConsumed42 = true;
    g_tokenRefreshInProgress42 = false;
    if (g_orig_PhotonDisconnect42 != NULL)
        g_orig_PhotonDisconnect42(NULL);
    else
        LOGI("[Fix] watchdog: Disconnect orig unavailable");
}
static void (*g_orig_UIOnStart)(void*, void*);
static void _DiagUIOnStart(void* th, void* mi)
{
    LOGI("[Fix] UI OnStart enter this=%p", th);
    g_orig_UIOnStart(th, mi);
    LOGI("[Fix] UI OnStart exit");
}

// ---- OctoHook fix diag: PlayFab guest-login flow (account class, obfuscated name) ----
// OnStart 0x2008F1C picks provider; LoginProvider 0x2009224(int provider):
//   1 = GooglePlayGames, 2 = AndroidDeviceID guest. LoginAndroid 0x2006144 calls
//   PlayFab LoginWithAndroidDeviceID. Log so we can verify the guest session starts.
static Il2CppClass* g_AccountClass = NULL; // resolved lazily by OnStart RVA (repack17)
static void* g_lastAccountThis = NULL;     // captured in _DiagAcctOnStart
static std::atomic<bool> g_acctOnStartRan{false}; // repack27: OnStart ran (by game or by us)
static void* g_acctOnStartRanFor = NULL; // [repack69] instance whose OnStart completed (dup guard)
static bool g_accountScanTried = false;
// Lazy account-class resolution (repack17): NEVER scan at load time --
// iterating all classes on the loader thread raced il2cpp initialization
// and hung startup on the grey screen (repack16 bug). Resolved on demand
// from the main thread (menu button), Assembly-CSharp image only.
static Il2CppClass* OctoResolveAccountClass()
{
    if (g_AccountClass != NULL || g_accountScanTried)
        return g_AccountClass;
    g_accountScanTried = true;
    if (API::il2cpp_domain_get == NULL || API::il2cpp_domain_get_assemblies == NULL ||
        API::il2cpp_image_get_class == NULL || API::il2cpp_class_get_methods == NULL)
        return NULL;
    auto* domain = API::il2cpp_domain_get();
    if (domain == NULL)
        return NULL;
    LOGI("[OctoHook] resolving account class (lazy scan)...");
    size_t asmCount = 0;
    const Il2CppAssembly** assemblies = API::il2cpp_domain_get_assemblies(domain, &asmCount);
    if (assemblies == NULL)
        return NULL;
    for (size_t a = 0; a < asmCount && g_AccountClass == NULL; a++)
    {
        const Il2CppAssembly* assembly = assemblies[a];
        if (assembly == NULL || assembly->image == NULL) continue;
        const Il2CppImage* image = assembly->image;
        const char* imageName = (image->name != NULL) ? image->name : "?";
        if (!contains_ci(imageName, "assembly-csharp")) continue;
        size_t count = (size_t)image->typeCount;
        if (count > 300000) continue;
        LOGI("[OctoHook] account scan: image=%s typeCount=%zu", imageName, count);
        for (size_t i = 0; i < count; i++)
        {
            if ((i & 0x3FF) == 0 && i > 0)
                LOGI("[OctoHook] account scan progress %zu/%zu classes", i, count);
            Il2CppClass* kls = (Il2CppClass*)API::il2cpp_image_get_class(image, (uint32_t)i);
            if (kls == NULL) continue;
            void* iter = NULL;
            const MethodInfo* mm;
            int mGuard = 0; // repack21: never spin forever inside one class
            while ((mm = API::il2cpp_class_get_methods(kls, &iter)) != NULL && ++mGuard < 8192)
            {
                if ((uintptr_t)mm->methodPointer == libaddress + _RelOff(0xC2B2AE3D25D46453ULL))
                {
                    g_AccountClass = kls;
                    break;
                }
            }
            if (g_AccountClass != NULL) break;
        }
    }
    LOGI("[OctoHook] account class resolved=%p", (void*)g_AccountClass);
    return g_AccountClass;
}

// ---- OctoHook repack22: fault guard + correct static-slot read ----
// bl_MainMenuUI.Start (disasm @0x1FEF27C-0x1FEF294) reads the account
// Instance as: pp = *(lib+0x4A857B0); kls = *pp; sf = *(kls+184); inst = *sf.
// repack21 skipped the *pp indirection, dereferenced garbage and crashed
// on Force guest login. The read is fault-guarded now; a bad slot logs
// and falls through to the class scan instead of crashing.
static sigjmp_buf g_octoGuardJmp;
static volatile bool g_octoGuardActive = false;
static void OctoGuardFaultHandler(int sig)
{
    if (g_octoGuardActive)
        siglongjmp(g_octoGuardJmp, 1);
    signal(sig, SIG_DFL);
    raise(sig);
}
static void* OctoAccountInstanceFromSlot()
{
    void* inst = NULL;
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_octoGuardActive = true;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
        void** ppClass = *(void***)(libaddress + _RelOff(0xC2B2AE3D237CBCFFULL));
        Il2CppClass* kls = (ppClass != NULL) ? *(Il2CppClass**)ppClass : NULL;
        if (kls != NULL)
        {
            void* sf = *(void**)((char*)kls + 184); // Il2CppClass.static_fields (disasm: [class,#184])
            g_AccountClass = kls; // repack24: remember class even when Instance is still NULL
            if (sf != NULL)
                inst = *(void**)sf; // static field #0 = Instance
        }
    }
    else
        LOGI("[OctoHook] static slot 0x4A857B0 read faulted (fast path aborted)");
    g_octoGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
    return inst;
}

// ---- OctoHook repack23: find or create the account instance ----
// Logs (repack21/22 runs) proved the static Instance slot stays NULL in
// the menu: MainMenuUI.Start's gate therefore skips OnStart forever, and
// the auth-panel button (bl_AuthPanelUI.OnButtonAuthAndroid) does not
// create it either. So if the slot has no instance, look for the object
// in the scene; failing that, create it properly (GameObject +
// AddComponent runs Awake automatically). Bare object_new + manual
// Instance publish is the last resort. Fault-guarded, step-logged.
// repack29: slot-chain readers for the init-flag class (slot 0x4A89A30,
// static bool field0; gates Account.Awake @0x20033C4 and Account.OnStart
// @0x2008FF0 via cbz) and the account Instance static (slot 0x4A857B0).
// Chain (from disasm): P = *(slot); klass = *P; sf = *(klass+184); field = *sf.
// repack31: plausibility-checked slot readers. The flag slot's *P holds an
// UNRESOLVED encoded value (ssb2_log-9: 0x200141eb) until the game's helper
// fixes it up; dereferencing it crashed our own hooks (Awake -> create
// FAULTED, OnStart -> entry FAULTED, LogException flight dump -> hard
// crash). Userspace heap/metadata pointers here are >= 0x100000000.
static bool OctoPtrPlausible(void* ptr)
{
    uintptr_t v = (uintptr_t)ptr;
    return v >= 0x100000000ULL && (v & 3) == 0;
}
static int OctoReadInitFlagByte()
{
    void** pp = *(void***)(libaddress + _RelOff(0xC2B2AE3D237C717FULL));
    if (!OctoPtrPlausible(pp)) return -1;
    Il2CppClass* k = *(Il2CppClass**)pp;
    if (!OctoPtrPlausible(k)) return -2;
    unsigned char* sf = *(unsigned char**)((char*)k + 184);
    if (!OctoPtrPlausible(sf)) return -3;
    return (int)*sf;
}
static void* OctoReadAccountInstanceStatic()
{
    void** pp = *(void***)(libaddress + _RelOff(0xC2B2AE3D237CBCFFULL));
    if (!OctoPtrPlausible(pp)) return NULL;
    Il2CppClass* k = *(Il2CppClass**)pp;
    if (!OctoPtrPlausible(k)) return NULL;
    void** sf = *(void***)((char*)k + 184);
    if (!OctoPtrPlausible(sf)) return NULL;
    return *sf;
}
static void* OctoCreateAccountInstance()
{
    Il2CppClass* kls = g_AccountClass;
    if (kls == NULL)
        return NULL;
    void* result = NULL;
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_octoGuardActive = true;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
                // repack30: initflag moved out of create -> OctoTryInitFlag() (own isolated guard).
        Il2CppDomain* domain = (API::il2cpp_domain_get != NULL) ? API::il2cpp_domain_get() : NULL;
        // Type object taken from the Instance field's type (static field @0x0)
        Il2CppObject* typeObj = NULL;
        if (domain != NULL && API::il2cpp_class_get_fields != NULL && API::il2cpp_type_get_object != NULL)
        {
            void* iter = NULL;
            const FieldInfo* f;
            int guardN = 0;
            while ((f = API::il2cpp_class_get_fields(kls, &iter)) != NULL && ++guardN < 512)
            {
                if (f->offset == 0 && f->type != NULL)
                {
                    typeObj = API::il2cpp_type_get_object(f->type);
                    break;
                }
            }
        }
        LOGI("[OctoHook] create-account: kls=%p typeObj=%p", (void*)kls, (void*)typeObj);
        // 1) already present in a loaded scene?
        if (typeObj != NULL && domain != NULL)
        {
            Il2CppClass* objClass = lib::il2cpp_find_class(domain, "UnityEngine", "Object");
            const MethodInfo* findM = objClass ? lib::il2cpp_find_method(objClass, "FindObjectOfType", 1) : NULL;
            LOGI("[OctoHook] create-account: FindObjectOfType mi=%p", (void*)findM);
            if (findM != NULL)
            {
                void* found = ((void*(*)(void*, void*))findM->methodPointer)((void*)typeObj, (void*)findM);
                LOGI("[OctoHook] create-account: FindObjectOfType -> %p", found);
                if (found != NULL)
                    result = found;
            }
        }
        // 2) create a GameObject and attach the component (Awake auto-runs)
        if (result == NULL && typeObj != NULL && domain != NULL)
        {
            Il2CppClass* goClass = lib::il2cpp_find_class(domain, "UnityEngine", "GameObject");
            const MethodInfo* goCtor = goClass ? lib::il2cpp_find_method(goClass, ".ctor", 0) : NULL;
            const MethodInfo* addComp = goClass ? lib::il2cpp_find_method(goClass, "AddComponent", 1) : NULL;
            LOGI("[OctoHook] create-account: GameObject=%p ctor=%p addComp=%p", (void*)goClass, (void*)goCtor, (void*)addComp);
            if (goClass != NULL && goCtor != NULL && addComp != NULL && API::il2cpp_object_new != NULL)
            {
                Il2CppObject* go = API::il2cpp_object_new(goClass);
                if (go != NULL)
                {
                    ((void(*)(void*, void*))goCtor->methodPointer)(go, (void*)goCtor);
                    void* comp = ((void*(*)(void*, void*, void*))addComp->methodPointer)(go, (void*)typeObj, (void*)addComp);
                    LOGI("[OctoHook] create-account: GameObject.AddComponent -> %p", comp);
                    if (comp != NULL)
                        result = comp;
                }
            }
        }
        // 3) last resort: bare managed object, published as Instance
        if (result == NULL && API::il2cpp_object_new != NULL)
        {
            Il2CppObject* bare = API::il2cpp_object_new(kls);
            LOGI("[OctoHook] create-account: bare object_new -> %p", (void*)bare);
            if (bare != NULL)
            {
                void* sf = *(void**)((char*)kls + 184);
                if (sf != NULL)
                    *(void**)sf = bare;
                result = bare;
            }
        }
        if (result != NULL)
        {
                        // repack30: Instance publish moved out -> OctoTryPublishInstance() (own isolated guard).
            g_lastAccountThis = result;
        }
    }
    else
        LOGI("[OctoHook] create-account FAULTED (caught by guard)");
    g_octoGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
    return result;
}

// repack32: ensure a static field (sf+off) of the class at slot
// lib+slotOff holds an instance. Resolve the class with the game's own
// helper fixup, take the field type, then FindObjectOfType ->
// (components only) GameObject+AddComponent -> bare object_new, and
// publish into the static field when it was null. Own fault guard.
// repack34: shared instance factory for a declared field type.
// Caller must hold a fault guard (managed throws are captured via
// runtime_invoke e2, never longjmp out). Resolution does NOT rely on
// il2cpp_class_from_type / type_get_class / type_get_name / is_subclass_of
// — all NULL in this build (ssb2_log-12). Class is resolved by reflecting
// the Type object's Name/Namespace and scanning assemblies with
// lib::il2cpp_find_class (proven working).
// repack35: resolve Il2CppClass* directly from Il2CppType (data union @+0,
// type enum @+10 in the bitfield word @+8). il2cpp_class_from_type /
// il2cpp_type_get_class / il2cpp_type_get_name are all NULL in this build
// and the System.Type get_Name reflection lookup failed (ssb2_log-13:
// "Method get_Name not found!"). CLASS(0x12): data.klass. GENERICINST(0x15):
// data.generic_class -> cached_class @+0x18, else definition class.
static bool OctoPtrInRange(const void* p);

// repack38: ssb2_log-16 — rewardSystem candidate FAULTED ensure (plausible
// read @+120 on a namespace-string pointer) and real-but-uninitialized
// classes (PlayFabDataSave, List<ShopItemStore> cached) were rejected.
// Likely: klass self-pointer is published only at class init; the game
// calls helper 0x1DAA9B0(klass) when word@+224 == 0. New validation:
// range -> name-sane (offset +16 proven by find_class) -> self-check ->
// game init -> self-offset scan (cached; also adjusts parent offset) ->
// name-sane accept. No +120-style reads before the name gate.
static int32_t g_octoSelfOff = 120;
static bool g_octoSelfOffKnown = false;

static bool OctoNameSane(const char* s, bool allowEmpty)
{
    if (s == NULL) return false;
    uintptr_t p = (uintptr_t)s;
    if (p < 0x100000000ULL || p > 0x800000000000ULL) return false;
    unsigned char c0 = (unsigned char)s[0];
    if (c0 == 0) return allowEmpty;
    if (!((c0 >= 'A' && c0 <= 'Z') || (c0 >= 'a' && c0 <= 'z') || c0 == '_')) return false;
    for (int i = 1; i < 160; i++)
    {
        unsigned char c = (unsigned char)s[i];
        if (c == 0) return true;
        if (c < 0x20 || c > 0x7E) return false;
    }
    return false;
}

static bool OctoKlassPlausible(Il2CppClass* k)
{
    if (!OctoPtrInRange((const void*)k)) return false;
    const char* nm = *(const char**)((char*)k + 16);
    if (!OctoNameSane(nm, false)) return false;
    return *(void**)((char*)k + 120) == (void*)k;
}

static Il2CppClass* OctoEnsureKlass(Il2CppClass* k)
{
    if (!OctoPtrInRange((const void*)k)) return NULL;
    const char* nm = *(const char**)((char*)k + 16);
    if (!OctoNameSane(nm, false)) return NULL;
    if (*(void**)((char*)k + 120) == (void*)k) return k;
    const char* ns = *(const char**)((char*)k + 24);
    if (OctoNameSane(ns, true)) return k;
    return NULL;
}

static Il2CppClass* OctoClassParent(Il2CppClass* k)
{
    return *(Il2CppClass**)((char*)k + 88);
}

static bool OctoPtrInRange(const void* p)
{
    uintptr_t v = (uintptr_t)p;
    return v >= 0x100000000ULL && v <= 0x800000000000ULL;
}

// repack37: tenum-free resolution. ssb2_log-15 diag: CLASS field types read
// word@+8 = 0x1D4C0 (bits16-23 = 0x01, not 0x12) while GENERICINST read
// 0x15 correctly — the bitfield layout in this build differs from the ref
// headers. Resolve by interpretation instead: generic_class first
// (cached_class/class-def validated), then d0 as plain class (validated).
static Il2CppClass* OctoKlassFromTypeInner(const Il2CppType* t, uint32_t* enumOut, bool* isDefOut)
{
    if (enumOut) *enumOut = 0;
    if (isDefOut) *isDefOut = false;
    if (t == NULL || !OctoPtrInRange(t)) return NULL;
    void* d0 = *(void**)(t);
    uint32_t word = *(const uint32_t*)((const char*)t + 8);
    if (enumOut) *enumOut = (word >> 16) & 0xFF;
    if (OctoPtrInRange(d0))
    {
        void* cached = *(void**)((char*)d0 + 0x18);
        if (OctoKlassPlausible((Il2CppClass*)cached)) return (Il2CppClass*)cached;
        // repack42: Il2CppGenericClass.cached_class may sit at +8 in this build
        void* cached8 = *(void**)((char*)d0 + 8);
        if (OctoKlassPlausible((Il2CppClass*)cached8)) return (Il2CppClass*)cached8;
        void* defType = *(void**)(d0);
        if (OctoPtrInRange(defType))
        {
            void* dk = *(void**)(defType);
            if (OctoKlassPlausible((Il2CppClass*)dk))
            {
                // For a plain CLASS d0 this reads image->name etc. and the
                // plausible check fails; only accept definition fallback
                // when d0 itself is NOT a plausible class.
                if (!OctoKlassPlausible((Il2CppClass*)d0))
                {
                    if (isDefOut) *isDefOut = true;
                    return (Il2CppClass*)dk;
                }
            }
        }
    }
    if (OctoKlassPlausible((Il2CppClass*)d0)) return (Il2CppClass*)d0;
    return NULL;
}

// repack42: fault-safe wrapper (ssb2_log-20: GENERICINST fields and
// rewardSystem faulted INSIDE OctoKlassFromType — garbage cached_class
// passed OctoPtrInRange then faulted on read; the per-field guard in
// initFields caught it but skipped the reflection fallback entirely).
// Inner guard returns NULL on fault so callers fall back to reflection.
static Il2CppClass* OctoKlassFromType(const Il2CppType* t, uint32_t* enumOut, bool* isDefOut)
{
    sigjmp_buf savedJB;
    memcpy(&savedJB, &g_octoGuardJmp, sizeof(savedJB));
    struct sigaction saF, oSegvF, oBusF;
    memset(&saF, 0, sizeof(saF));
    saF.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&saF.sa_mask);
    saF.sa_flags = 0;
    sigaction(SIGSEGV, &saF, &oSegvF);
    sigaction(SIGBUS, &saF, &oBusF);
    Il2CppClass* volatile res = NULL;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
        g_octoGuardActive = true;
        res = OctoKlassFromTypeInner(t, enumOut, isDefOut);
    }
    g_octoGuardActive = false;
    memcpy(&g_octoGuardJmp, &savedJB, sizeof(savedJB));
    sigaction(SIGSEGV, &oSegvF, NULL);
    sigaction(SIGBUS, &oBusF, NULL);
    return res;
}

static bool OctoIsPrimitiveOrStructName(const char* ns, const char* nm)
{
    if (ns == NULL || nm == NULL) return false;
    if (strcmp(ns, "System") == 0)
    {
        static const char* names[] = {"Boolean","Byte","SByte","Int16","UInt16","Int32","UInt32","Int64","UInt64","Single","Double","Char","Decimal","DateTime","TimeSpan","Guid","IntPtr","UIntPtr","String", NULL};
        for (int i = 0; names[i] != NULL; i++)
            if (strcmp(nm, names[i]) == 0) return true;
    }
    if (strcmp(ns, "UnityEngine") == 0)
    {
        static const char* names[] = {"Vector2","Vector3","Vector4","Quaternion","Color","Color32","Rect","Bounds","Matrix4x4","Plane","Ray","LayerMask","Vector2Int","Vector3Int","RangeInt","RectInt","BoundsInt", NULL};
        for (int i = 0; names[i] != NULL; i++)
            if (strcmp(nm, names[i]) == 0) return true;
    }
    return false;
}

// repack36: name-only method search (lib::il2cpp_find_method skips
// "generic" methods via a possibly-misread flag and failed get_Name on
// System.Type in ssb2_log-13, while get_Namespace matched).
static const MethodInfo* OctoFindMethodByNameOnly(Il2CppClass* kls, const char* mname)
{
    if (kls == NULL || API::il2cpp_class_get_methods == NULL) return NULL;
    void* iter = NULL;
    const MethodInfo* m;
    while ((m = API::il2cpp_class_get_methods(kls, &iter)) != NULL)
    {
        if (m->name != NULL && strcmp(m->name, mname) == 0) return m;
    }
    return NULL;
}

static Il2CppClass* OctoKlassViaReflection(Il2CppDomain* domain, Il2CppObject* typeObj, const char* label)
{
    if (domain == NULL || typeObj == NULL || API::il2cpp_runtime_invoke == NULL) return NULL;
    Il2CppClass* rtKls = *(Il2CppClass**)typeObj;
    Il2CppClass* typeCls = lib::il2cpp_find_class(domain, "System", "Type");
    Il2CppClass* searches[2];
    searches[0] = rtKls;
    searches[1] = typeCls;
    for (int s = 0; s < 2; s++)
    {
        if (searches[s] == NULL) continue;
        const MethodInfo* nameM = OctoFindMethodByNameOnly(searches[s], "get_Name");
        const MethodInfo* nsM = OctoFindMethodByNameOnly(searches[s], "get_Namespace");
        LOGI("[OctoHook] %s: reflect search[%d] kls=%p nameM=%p nsM=%p", label, s, (void*)searches[s], (const void*)nameM, (const void*)nsM);
        if (nameM == NULL) continue;
        std::string tnS, nsS;
        {
            void* prm[1] = {0};
            Il2CppException* ee = NULL;
            Il2CppObject* rr = API::il2cpp_runtime_invoke(nameM, typeObj, prm, &ee);
            if (rr != NULL && ee == NULL) tnS = to_string((Il2CppString*)rr);
            LOGI("[OctoHook] %s: reflect get_Name -> %p raised=%d [%s]", label, (void*)rr, ee ? 1 : 0, tnS.c_str());
        }
        if (nsM != NULL)
        {
            void* prm[1] = {0};
            Il2CppException* ee = NULL;
            Il2CppObject* rr = API::il2cpp_runtime_invoke(nsM, typeObj, prm, &ee);
            if (rr != NULL && ee == NULL) nsS = to_string((Il2CppString*)rr);
        }
        if (!tnS.empty())
        {
            Il2CppClass* found = lib::il2cpp_find_class(domain, nsS.c_str(), tnS.c_str());
            LOGI("[OctoHook] %s: reflect find_class(%s.%s) -> %p", label, nsS.c_str(), tnS.c_str(), (void*)found);
            if (found != NULL) return found;
        }
    }
    return NULL;
}

static bool OctoIsUnityObjectKlass(Il2CppClass* kls)
{
    // repack38: guarded walk (range + name-sane before every dereference;
    // parent offset adjusted by discovered self-ptr offset).
    Il2CppClass* cur = kls;
    for (int i = 0; cur != NULL && i < 16; i++)
    {
        if (!OctoPtrInRange((const void*)cur)) break;
        const char* nm = *(const char**)((char*)cur + 16);
        const char* ns = *(const char**)((char*)cur + 24);
        if (nm != NULL && ns != NULL && OctoNameSane(nm, false) && OctoNameSane(ns, true) && strcmp(nm, "Object") == 0 && strcmp(ns, "UnityEngine") == 0)
            return true;
        cur = OctoClassParent(cur);
    }
    return false;
}

static void OctoInvokeParamlessCtor(void* obj, Il2CppClass* kls, const char* label)
{
    if (obj == NULL || kls == NULL || API::il2cpp_runtime_invoke == NULL) return;
    const MethodInfo* ctor = lib::il2cpp_find_method(kls, ".ctor", 0);
    if (ctor == NULL) return;
    void* prm[1] = {0};
    Il2CppException* ee = NULL;
    API::il2cpp_runtime_invoke(ctor, (Il2CppObject*)obj, prm, &ee);
    LOGI("[OctoHook] %s: .ctor invoke on %p raised=%d", label, obj, ee ? 1 : 0);
}

// repack35: fill NULL reference fields of a freshly created instance.
// AddComponent via runtime_invoke does NOT run the managed .ctor here
// (ssb2_log-13: bl_PlayDataBasse lists/DataSaveCatalogs all null ->
// ClearAllCatalogs NRE). Create missing CLASS/GENERICINST fields with
// object_new (+ .ctor), skipping strings, arrays, valuetypes and
// UnityEngine.Object-derived types (no native side). Recurse (depth<=2)
// into MaddnessGames plain classes (e.g. PlayFabDataSave dictionaries).
// repack43: create an instance through reflection (Activator.CreateInstance)
// for GENERICINST fields: object_new on the open generic definition
// returned NULL for every List`1 field (ssb2_log-21) and the instantiated
// klass is unreachable by name. Activator builds the exact instantiated
// type from the RuntimeType object (il2cpp_type_get_object result).
// Overload pick: param_name(0)!=NULL && param_name(1)==NULL, preferring
// param name "type" (parameters_count layout proved unreliable, log-10).
static void* OctoCreateViaActivator(Il2CppDomain* dom, Il2CppObject* typeObj, const char* label)
{
    if (dom == NULL || typeObj == NULL || API::il2cpp_runtime_invoke == NULL) return NULL;
    Il2CppClass* actKls = lib::il2cpp_find_class(dom, "System", "Activator");
    if (actKls == NULL || API::il2cpp_class_get_methods == NULL) return NULL;
    const MethodInfo* chosen = NULL;
    const MethodInfo* fallback = NULL;
    void* iter = NULL;
    const MethodInfo* m;
    int gn = 0;
    while ((m = API::il2cpp_class_get_methods(actKls, &iter)) != NULL && ++gn < 256)
    {
        if (m->name == NULL || strcmp(m->name, "CreateInstance") != 0) continue;
        const char* p0 = (API::il2cpp_method_get_param_name != NULL) ? API::il2cpp_method_get_param_name(m, 0) : NULL;
        const char* p1 = (API::il2cpp_method_get_param_name != NULL) ? API::il2cpp_method_get_param_name(m, 1) : NULL;
        LOGI("[OctoHook] %s: Activator.CreateInstance cand=%p p0=%s p1=%s", label, (const void*)m, p0 ? p0 : "<null>", p1 ? p1 : "<null>");
        if (p0 != NULL && p1 == NULL)
        {
            if (fallback == NULL) fallback = m;
            if (strcmp(p0, "type") == 0 && chosen == NULL) chosen = m;
        }
    }
    if (chosen == NULL) chosen = fallback;
    if (chosen == NULL) return NULL;
    void* prm[1] = { typeObj };
    Il2CppException* ee = NULL;
    Il2CppObject* r = API::il2cpp_runtime_invoke(chosen, NULL, prm, &ee);
    LOGI("[OctoHook] %s: Activator.CreateInstance -> %p raised=%d", label, (void*)r, ee ? 1 : 0);
    if (ee != NULL || r == NULL) return NULL;
    return (void*)r;
}

static void OctoInitMissingRefFields(void* inst, Il2CppClass* kls, const char* label, int depth)
{
    if (inst == NULL || kls == NULL || depth > 0) return; // repack41: no recursion (single guard buffer); PlayFabDataSave dicts come from its .ctor
    if (API::il2cpp_class_get_fields == NULL || API::il2cpp_object_new == NULL) return;
    // repack41: per-field fault guard (ssb2_log-19: fault on MainBundles
    // aborted all remaining fields AND the publish). Save/restore the
    // caller's guard buffer (ensure's setjmp) around the loop.
    sigjmp_buf savedJB;
    memcpy(&savedJB, &g_octoGuardJmp, sizeof(savedJB));
    struct sigaction saF, oSegvF, oBusF;
    memset(&saF, 0, sizeof(saF));
    saF.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&saF.sa_mask);
    saF.sa_flags = 0;
    sigaction(SIGSEGV, &saF, &oSegvF);
    sigaction(SIGBUS, &saF, &oBusF);
    void* volatile iter = NULL;
    const FieldInfo* volatile f = NULL;
    volatile int gn = 0;
    while ((f = API::il2cpp_class_get_fields(kls, (void**)&iter)) != NULL && ++gn < 512)
    {
        if (sigsetjmp(g_octoGuardJmp, 1) == 0)
        {
            g_octoGuardActive = true;
            if (f->type == NULL) { g_octoGuardActive = false; continue; }
            if (f->offset < 0x10) { g_octoGuardActive = false; continue; } // static fields / object header guard
            char* slot = (char*)inst + f->offset;
            void* cur = *(void**)slot;
            if (cur != NULL) { g_octoGuardActive = false; continue; }
            // repack40: instance-field tenum IS reliable (w8=0x120006 CLASS,
            // 0x150006 GENERICINST, 0x0e STRING, 0x1c OBJECT).
            uint32_t w8 = *(const uint32_t*)((const char*)f->type + 8);
            uint32_t tenum = (w8 >> 16) & 0xFF;
            if (tenum != 0x12 && tenum != 0x15) { g_octoGuardActive = false; continue; }
            void* d0 = *(void**)(f->type);
            LOGI("[OctoHook] initFields %s(d=%d): null field %s off=%d d0=%p w8=%x", label, depth, f->name ? f->name : "?", (int)f->offset, d0, w8);
            uint32_t fe = 0; bool fdef = false;
            Il2CppClass* fkls = OctoKlassFromType(f->type, &fe, &fdef);
            LOGI("[OctoHook] initFields %s: field %s direct=%p", label, f->name ? f->name : "?", (void*)fkls);
            Il2CppObject* ftObjSaved = NULL;
            Il2CppDomain* domSaved = NULL;
            char lblSaved[64];
            lblSaved[0] = 0;
            snprintf(lblSaved, sizeof(lblSaved), "%s.%s", label, f->name ? f->name : "?");
            if (fkls == NULL || tenum == 0x15)
            {
                // repack43: GENERICINST always needs the RuntimeType object
                // (instantiated klass unreachable by name; Activator below)
                ftObjSaved = (API::il2cpp_type_get_object != NULL) ? API::il2cpp_type_get_object(f->type) : NULL;
                domSaved = (API::il2cpp_domain_get != NULL) ? API::il2cpp_domain_get() : NULL;
                LOGI("[OctoHook] initFields %s: field %s reflect ftObj=%p dom=%p", label, f->name ? f->name : "?", (void*)ftObjSaved, (void*)domSaved);
                if (fkls == NULL && ftObjSaved != NULL && domSaved != NULL)
                    fkls = OctoKlassViaReflection(domSaved, ftObjSaved, lblSaved);
            }
            if (fkls == NULL)
            {
                LOGI("[OctoHook] initFields %s(d=%d): field %s unresolved, skip", label, depth, f->name ? f->name : "?");
                g_octoGuardActive = false;
                continue;
            }
            const char* fnm = fkls->name ? fkls->name : "?";
            const char* fns = fkls->namespaze ? fkls->namespaze : "?";
            if (OctoIsPrimitiveOrStructName(fns, fnm))
            {
                LOGI("[OctoHook] initFields %s(d=%d): skip primitive/struct field %s (%s.%s)", label, depth, f->name ? f->name : "?", fns, fnm);
                g_octoGuardActive = false;
                continue;
            }
            if (strcmp(fnm, "bl_SavedDataBaseSO") == 0)
            {
                LOGI("[OctoHook] initFields %s(d=%d): skip MonoBehaviour field %s", label, depth, f->name ? f->name : "?");
                g_octoGuardActive = false;
                continue;
            }
            if (OctoIsUnityObjectKlass(fkls))
            {
                LOGI("[OctoHook] initFields %s(d=%d): skip UnityObject field %s (%s.%s)", label, depth, f->name ? f->name : "?", fns, fnm);
                g_octoGuardActive = false;
                continue;
            }
            void* made = NULL;
            bool viaActivator = false;
            if (tenum == 0x15 && ftObjSaved != NULL && domSaved != NULL)
            {
                // repack43: object_new on the open List`1 definition returns
                // NULL (ssb2_log-21); Activator builds the instantiated type
                made = OctoCreateViaActivator(domSaved, ftObjSaved, lblSaved);
                viaActivator = made != NULL;
            }
            if (made == NULL) made = API::il2cpp_object_new(fkls);
            LOGI("[OctoHook] initFields %s(d=%d): field %s off=%d type=%s.%s def=%d act=%d -> %p", label, depth, f->name ? f->name : "?", (int)f->offset, fns, fnm, fdef ? 1 : 0, viaActivator ? 1 : 0, made);
            if (made == NULL) { g_octoGuardActive = false; continue; }
            if (!viaActivator) OctoInvokeParamlessCtor(made, fkls, label);
            *(void**)slot = made;
            ((void (*)(void*, void*))(libaddress + _RelOff(0xC2B2AE3D260E4367ULL)))(slot, made);
            g_octoGuardActive = false;
        }
        else
        {
            g_octoGuardActive = false;
            LOGI("[OctoHook] initFields %s: field %s FAULTED (skip)", label, (f != NULL && f->name != NULL) ? f->name : "?");
        }
    }
    memcpy(&g_octoGuardJmp, &savedJB, sizeof(savedJB));
    sigaction(SIGSEGV, &oSegvF, NULL);
    sigaction(SIGBUS, &oBusF, NULL);
}

static void* OctoCreateInstanceForFieldType(Il2CppClass* declKls, int fieldOff, const char* label)
{
    if (declKls == NULL || API::il2cpp_class_get_fields == NULL || API::il2cpp_type_get_object == NULL ||
        API::il2cpp_domain_get == NULL)
        return NULL;
    Il2CppDomain* domain = API::il2cpp_domain_get();
    if (domain == NULL) return NULL;
    const FieldInfo* fFound = NULL;
    Il2CppObject* typeObj = NULL;
    void* iter = NULL;
    const FieldInfo* f;
    int gn = 0;
    while ((f = API::il2cpp_class_get_fields(declKls, &iter)) != NULL && ++gn < 512)
    {
        if (f->offset == fieldOff && f->type != NULL)
        {
            fFound = f;
            typeObj = API::il2cpp_type_get_object(f->type);
            break;
        }
    }
    LOGI("[OctoHook] createForField %s: field=%p typeObj=%p", label, (void*)fFound, (void*)typeObj);
    if (fFound == NULL || typeObj == NULL) return NULL;
    // repack36: resolution chain. repack35 FAULTED here (ssb2_log-14:
    // validate-before-deref now: range + class self-pointer checks).
    // Order: reflection (custom name-only search) -> direct f->type ->
    // RuntimeType's Il2CppType (typeObj+0x10). Raw diag first (%p only).
    Il2CppClass* wantKls = NULL;
    {
        uint32_t tEnum = 0; bool tIsDef = false;
        LOGI("[OctoHook] createForField %s: diag fType=%p d0=%p word=%x w12=%x typeObjKls=%p",
             label, (void*)fFound->type, *(void**)(fFound->type),
             *(const uint32_t*)((const char*)fFound->type + 8),
             *(const uint32_t*)((const char*)fFound->type + 12),
             typeObj ? *(void**)typeObj : NULL);
        wantKls = OctoKlassViaReflection(domain, typeObj, label);
        if (wantKls == NULL && fFound != NULL)
        {
            wantKls = OctoKlassFromType(fFound->type, &tEnum, &tIsDef);
            LOGI("[OctoHook] createForField %s: direct fType klass=%p enum=0x%x def=%d", label, (void*)wantKls, tEnum, tIsDef ? 1 : 0);
        }
        if (wantKls == NULL && typeObj != NULL)
        {
            void* rt2 = *(void**)((char*)typeObj + 0x10);
            LOGI("[OctoHook] createForField %s: diag rtType=%p", label, rt2);
            if ((uintptr_t)rt2 >= 0x100000000ULL && (uintptr_t)rt2 <= 0x800000000000ULL)
                wantKls = OctoKlassFromType((const Il2CppType*)rt2, &tEnum, &tIsDef);
            LOGI("[OctoHook] createForField %s: rtType klass=%p enum=0x%x def=%d", label, (void*)wantKls, tEnum, tIsDef ? 1 : 0);
        }
        const char* wns = "?"; const char* wn = "?";
        if (wantKls != NULL)
        {
            if (wantKls->namespaze != NULL) wns = wantKls->namespaze;
            if (wantKls->name != NULL) wn = wantKls->name;
        }
        LOGI("[OctoHook] createForField %s: resolved klass=%p enum=0x%x def=%d %s.%s", label, (void*)wantKls, tEnum, tIsDef ? 1 : 0, wns, wn);
    }
    LOGI("[OctoHook] createForField %s: wantKls=%p", label, (void*)wantKls);
    void* created = NULL;
    if (API::il2cpp_runtime_invoke != NULL)
    {
        Il2CppClass* objClass = lib::il2cpp_find_class(domain, "UnityEngine", "Object");
        const MethodInfo* findM = objClass ? lib::il2cpp_find_method(objClass, "FindObjectOfType", 1) : NULL;
        if (findM != NULL)
        {
            void* prm[1] = {(void*)typeObj};
            Il2CppException* ee = NULL;
            Il2CppObject* rr = API::il2cpp_runtime_invoke(findM, NULL, prm, &ee);
            LOGI("[OctoHook] createForField %s: FindObjectOfType(invoke) -> %p raised=%d", label, (void*)rr, ee ? 1 : 0);
            if (ee == NULL && rr != NULL) created = rr;
        }
    }
    if (created == NULL && API::il2cpp_runtime_invoke != NULL && API::il2cpp_object_new != NULL)
    {
        Il2CppClass* goClass = lib::il2cpp_find_class(domain, "UnityEngine", "GameObject");
        const MethodInfo* goCtor = goClass ? lib::il2cpp_find_method(goClass, ".ctor", 0) : NULL;
        const MethodInfo* addComp = goClass ? lib::il2cpp_find_method(goClass, "AddComponent", 1) : NULL;
        if (goClass != NULL && goCtor != NULL && addComp != NULL)
        {
            Il2CppObject* go = API::il2cpp_object_new(goClass);
            if (go != NULL)
            {
                void* prm0[1] = {0};
                Il2CppException* ee0 = NULL;
                API::il2cpp_runtime_invoke(goCtor, go, prm0, &ee0);
                if (ee0 == NULL)
                {
                    void* prm1[1] = {(void*)typeObj};
                    Il2CppException* ee1 = NULL;
                    Il2CppObject* comp = API::il2cpp_runtime_invoke(addComp, go, prm1, &ee1);
                    LOGI("[OctoHook] createForField %s: AddComponent(invoke) -> %p raised=%d", label, (void*)comp, ee1 ? 1 : 0);
                    if (ee1 == NULL && comp != NULL) created = comp;
                }
            }
        }
    }
    if (created == NULL && wantKls != NULL && API::il2cpp_object_new != NULL)
    {
        Il2CppObject* bare = API::il2cpp_object_new(wantKls);
        LOGI("[OctoHook] createForField %s: object_new -> %p", label, (void*)bare);
        if (bare != NULL)
        {
            created = bare;
            // il2cpp_object_new zero-inits only; run managed .ctor ourselves.
            OctoInvokeParamlessCtor(bare, wantKls, label);
        }
    }
    if (created != NULL && wantKls != NULL)
        OctoInitMissingRefFields(created, wantKls, label, 0);
    return created;
}

static void OctoEnsureStaticFieldInstance(const char* label, uintptr_t slotOff, int sfOff)
{
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_octoGuardActive = true;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
        void** pp = *(void***)(libaddress + slotOff);
        LOGI("[OctoHook] ensure %s: step0 slotP=%p", label, (void*)pp);
        if (pp != NULL)
            ((void (*)(void*))(libaddress + _RelOff(0xC2B2AE3D260E4333ULL)))(pp);
        Il2CppClass* kls = pp ? *(Il2CppClass**)pp : NULL;
        const char* cn = "?";
        if (kls != NULL && API::il2cpp_class_get_name != NULL)
        {
            const char* nm = API::il2cpp_class_get_name(kls);
            if (nm != NULL) cn = nm;
        }
        LOGI("[OctoHook] ensure %s: step1 class=%p name=%s", label, (void*)kls, cn);
        if (kls != NULL)
        {
            void** sf = *(void***)((char*)kls + 184);
            void* cur = sf ? *(void**)((char*)sf + sfOff) : NULL;
            LOGI("[OctoHook] ensure %s: step2 sf=%p cur=%p", label, (void*)sf, cur);
            if (sf != NULL && cur == NULL)
            {
                void* created = OctoCreateInstanceForFieldType(kls, sfOff, label);
                if (created != NULL)
                {
                    *(void**)((char*)sf + sfOff) = created;
                    LOGI("[OctoHook] ensure %s: step7 published verify=%p", label, *(void**)((char*)sf + sfOff));
                }
                else
                    LOGI("[OctoHook] ensure %s: step7 FAILED to create instance", label);
            }
            else if (sf != NULL)
                LOGI("[OctoHook] ensure %s: already set cur=%p", label, cur);
        }
    }
    else
        LOGI("[OctoHook] ensure %s FAULTED (isolated)", label);
    g_octoGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
}

// repack30: OctoTryInitFlag / OctoTryPublishInstance run in their OWN
// fault guards, called from the Force runner (main thread) OUTSIDE
// OctoCreateAccountInstance's guard. repack29 inlined both into create's
// guarded block; a fault there (before the first LOGI — ssb2_log-8 shows
// "create-account FAULTED" x2 and no initflag line) aborted the entire
// create path and Force found no instance at all. Step-wise %p-only
// logging (no %s class-name call) locates any faulting step, and a fault
// in either helper now only loses that step, never the create flow.
static void OctoTryInitFlag()
{
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_octoGuardActive = true;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
        void** ppF = *(void***)(libaddress + _RelOff(0xC2B2AE3D237C717FULL));
        LOGI("[OctoHook] initflag step0 P=%p runtime_class_init api=%p", (void*)ppF, (void*)API::il2cpp_runtime_class_init);
        void* rawF = ppF ? *ppF : NULL;
        LOGI("[OctoHook] initflag step1 raw *P=%p (unresolved until helper fixup)", rawF);
        // repack31: call the game's helper BEFORE interpreting *P as a
        // class (game does exactly this in Awake/OnStart static-init before
        // the gate-byte read). ssb2_log-9: raw *P=0x200141eb garbage;
        // il2cpp_runtime_class_init api=0x0 (NULL in this build).
        LOGI("[OctoHook] initflag step2 calling game helper 0x1DAA87C(P=%p)", (void*)ppF);
        ((void (*)(void*))(libaddress + _RelOff(0xC2B2AE3D260E4333ULL)))(ppF);
        Il2CppClass* klsF = ppF ? *(Il2CppClass**)ppF : NULL;
        LOGI("[OctoHook] initflag step2 done class=%p", (void*)klsF);
        unsigned char* sfF = klsF ? *(unsigned char**)((char*)klsF + 184) : NULL;
        LOGI("[OctoHook] initflag step3 sf=%p byte=%d", (void*)sfF, sfF ? (int)*sfF : -1);
        if (klsF != NULL && sfF == NULL && API::il2cpp_runtime_class_init != NULL)
        {
            LOGI("[OctoHook] initflag step4 calling il2cpp_runtime_class_init(class=%p)", (void*)klsF);
            API::il2cpp_runtime_class_init(klsF);
            sfF = *(unsigned char**)((char*)klsF + 184);
            LOGI("[OctoHook] initflag step4 done sf=%p byte=%d", (void*)sfF, sfF ? (int)*sfF : -1);
        }
        if (sfF != NULL)
        {
            *sfF = 1;
            LOGI("[OctoHook] initflag step5 static bool set=1 verify=%d", (int)*sfF);
        }
        else
            LOGI("[OctoHook] initflag step5 no static_fields, flag NOT set");
    }
    else
        LOGI("[OctoHook] initflag FAULTED (isolated; create flow continues)");
    g_octoGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
}

static void OctoTryPublishInstance(void* inst)
{
    if (inst == NULL)
        return;
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_octoGuardActive = true;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
        void** ppA = *(void***)(libaddress + _RelOff(0xC2B2AE3D237CBCFFULL));
        Il2CppClass* klsA = ppA ? *(Il2CppClass**)ppA : NULL;
        LOGI("[OctoHook] publish step1 P=%p class=%p inst=%p", (void*)ppA, (void*)klsA, inst);
        if (klsA != NULL)
        {
            void** sfA = *(void***)((char*)klsA + 184);
            LOGI("[OctoHook] publish step2 sf=%p cur=%p", (void*)sfA, sfA ? *sfA : NULL);
            if (sfA == NULL)
            {
                LOGI("[OctoHook] publish step2b calling game helper 0x1DAA87C(P=%p)", (void*)ppA);
                ((void (*)(void*))(libaddress + _RelOff(0xC2B2AE3D260E4333ULL)))(ppA);
                sfA = *(void***)((char*)klsA + 184);
                LOGI("[OctoHook] publish step2b done sf=%p cur=%p", (void*)sfA, sfA ? *sfA : NULL);
            }
            if (sfA != NULL && *sfA == NULL)
            {
                *sfA = inst;
                LOGI("[OctoHook] publish step3 Instance set verify=%p", *sfA);
            }
        }
    }
    else
        LOGI("[OctoHook] publish FAULTED (isolated; flow continues)");
    g_octoGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
}

static void* OctoGetAccountInstance()
{
    if (g_lastAccountThis != NULL)
    {
        Il2CppClass* k = *(Il2CppClass**)g_lastAccountThis;
        if (g_AccountClass == NULL || k == g_AccountClass)
            return g_lastAccountThis;
    }
    // repack21 fast path (disasm-verified): bl_MainMenuUI.Start loads the
    // account Instance from the class slot at lib+0x4A857B0:
    //   klass = *(slot); static_fields = *(klass+184); inst = *(static_fields+0)
    // OnStart is called only when inst != NULL (tbz @0x1FEF2B0). That gate
    // fails at menu start (account object not created yet), so OnStart never
    // ran and g_lastAccountThis stayed NULL. Reading the same slot later,
    // once the account object exists, avoids the full class scan entirely.
    {
        void* inst = OctoAccountInstanceFromSlot();
        if (inst != NULL)
        {
            LOGI("[OctoHook] account instance via static slot 0x4A857B0 = %p (class=%p)", inst, (void*)g_AccountClass);
            g_lastAccountThis = inst;
            return inst;
        }
    }
    if (g_AccountClass != NULL)
    {
        void* created = OctoCreateAccountInstance();
        if (created != NULL)
        {
            LOGI("[OctoHook] account instance via create path = %p", created);
            return created;
        }
    }
    Il2CppClass* kls = OctoResolveAccountClass();
    if (kls != NULL && kls->static_fields != NULL)
    {
        void* inst = *(void**)kls->static_fields; // Instance backing field @ static +0x0
        if (inst != NULL)
            return inst;
    }
    if (kls != NULL)
    {
        // repack24: class found by scan but Instance still NULL -> create it
        g_AccountClass = kls;
        void* created = OctoCreateAccountInstance();
        if (created != NULL)
        {
            LOGI("[OctoHook] account instance via create path (post-scan) = %p", created);
            return created;
        }
    }
    return NULL;
}

// ---- OctoHook repack20: Force guest login deferred to the Unity main thread ----
// The ImGui button runs on the render thread (eglSwapBuffers); resolving the
// account class / calling game code there froze the game (repack19 report).
// Queue the request from the button; execute it from main-thread hooks
// (Button.Press after the original press, IsClientLoggedIn).
static std::atomic<bool> g_forceGuestRunning{false};
static void OctoQueueForceGuest()
{
    g_pendingForceGuest = true;
    LOGI("[OctoHook] Force guest login QUEUED (accountThis=%p). Runs on main thread automatically (acct-awake/menu pumps).", g_lastAccountThis); // [repack68]
}
static void OctoRunPendingForceGuest(const char* where)
{
    if (!g_pendingForceGuest.exchange(false))
        return;
    static std::atomic<int64_t> g_forceGuestSinceMs{0};
    int64_t nowMsFr = (int64_t)std::chrono::duration_cast<std::chrono::milliseconds>(
        std::chrono::steady_clock::now().time_since_epoch()).count();
    if (g_forceGuestRunning.exchange(true))
    {
        int64_t sinceMs = g_forceGuestSinceMs.load();
        if (sinceMs == 0 || nowMsFr - sinceMs <= 5000)
        {
            LOGI("[OctoHook] Force guest login already running (from %s), skipping", where);
            return;
        }
        // repack33: previous run escaped via managed-exception longjmp
        // (ssb2_log-11) leaving the flag + signal handlers stale. Reset.
        LOGI("[OctoHook] Force guest login stuck %lldms — resetting flag/handlers and retrying",
             (long long)(nowMsFr - sinceMs));
        signal(SIGSEGV, SIG_DFL);
        signal(SIGBUS, SIG_DFL);
        g_octoGuardActive = false;
        g_forceGuestSinceMs.store(nowMsFr);
    }
    else
        g_forceGuestSinceMs.store(nowMsFr);
    _FixConnectWatchdog42(where); // [repack69] main-thread tick for stuck-connect recovery
    if (!g_forceGuestBypass42.exchange(false) && OctoPlayFabLoggedIn()) // [repack71] bypass consumed here
    {                          // [repack69] session already alive: a second LoginProvider only races CombinedInfo/token flow
        // [repack81] NOTE: repack80 tried to only skip for the same instance
        // (re-login when instance changed) but that broke FIRST MP entry on
        // device; reverted to the repack73-proven skip. Re-entry is handled
        // by TokenRefresh bypass + survivor-instance fixes instead.
        LOGI("[OctoHook] Force guest login from %s SKIPPED: PlayFab already logged in", where);
        g_forceGuestRunning = false;
        g_forceGuestSinceMs.store(0);
        return;
    }
    LOGI("[OctoHook] Force guest login RUNNING on main thread (from %s): resolving instance...", where);
    OctoTryInitFlag(); // repack30: isolated; must run before Awake/OnStart gate reads
    OctoEnsureStaticFieldInstance("flag.sf8", 0x4A89A30, 8); // repack32: PhotonToken handler object
    OctoEnsureStaticFieldInstance("loadinv.singleton", 0x4A89000 + 1272, 0); // repack32: CombinedInfo tail
    OctoEnsureStaticFieldInstance("pttail.singleton", 0x4A85000 + 120, 0); // repack32: PhotonToken handler tail
    void* inst = OctoGetAccountInstance();
    OctoTryPublishInstance(inst); // repack30: isolated
    LOGI("[OctoHook] Force guest login: account instance=%p", inst);
    if (inst != NULL)
    {
        // repack22: pass the real LoginProvider MethodInfo (not NULL) and
        // call under the fault guard so a bad call is logged, not fatal.
        // repack27: if OnStart never ran (MainMenuUI gate skipped it), call
        // OnStart instead of LoginProvider directly: OnStart initializes
        // account fields that the login-result handler later dereferences
        // (repack26 log: LR45A4 never exited, CombinedInfo/PhotonToken
        // never reached). OnStart itself calls LoginProvider (forced to 2
        // by our hook). If OnStart already ran, call LoginProvider directly.
        bool useOnStart = (g_acctOnStartRanFor != inst); // [repack69] per-instance: fresh instance still needs its OnStart even if a previous one ran
        uintptr_t targetRva = useOnStart ? 0x2008F1C : 0x2009224;
        void* loginMi = NULL;
        {
            Il2CppClass* kls = (g_AccountClass != NULL) ? g_AccountClass : *(Il2CppClass**)inst;
            void* iter = NULL;
            const MethodInfo* mm;
            int guardN = 0;
            while (kls != NULL && API::il2cpp_class_get_methods != NULL &&
                   (mm = API::il2cpp_class_get_methods(kls, &iter)) != NULL && ++guardN < 8192)
            {
                if ((uintptr_t)mm->methodPointer == libaddress + targetRva)
                {
                    loginMi = (void*)mm;
                    break;
                }
            }
        }
        LOGI("[OctoHook] Force guest login: calling %s(inst=%p, mi=%p)...",
             useOnStart ? "Account.OnStart" : "LoginProvider(2)", inst, loginMi);
        struct sigaction sa, oldSegv, oldBus;
        memset(&sa, 0, sizeof(sa));
        sa.sa_handler = OctoGuardFaultHandler;
        sigemptyset(&sa.sa_mask);
        sa.sa_flags = 0;
        sigaction(SIGSEGV, &sa, &oldSegv);
        sigaction(SIGBUS, &sa, &oldBus);
        g_octoGuardActive = true;
        if (sigsetjmp(g_octoGuardJmp, 1) == 0)
        {
            if (useOnStart)
                ((void(*)(void*, void*))(libaddress + targetRva))(inst, loginMi);
            else
                ((void(*)(void*, int, void*))(libaddress + targetRva))(inst, 2, loginMi);
            LOGI("[OctoHook] Force guest login: %s returned", useOnStart ? "OnStart" : "LoginProvider");
        }
        else
            LOGI("[OctoHook] Force guest login: entry call FAULTED (caught by guard) inst=%p mi=%p", inst, loginMi);
        g_octoGuardActive = false;
        sigaction(SIGSEGV, &oldSegv, NULL);
        sigaction(SIGBUS, &oldBus, NULL);
    }
    else
    {
        LOGI("[OctoHook] Force guest login: instance NOT found, nothing called");
        g_pendingForceGuest = true; // [repack68] re-arm: account instance appears after MainMenu/Awake
    }
    g_forceGuestRunning = false;
    g_forceGuestSinceMs.store(0);
}

// [repack73] account persistence across scene loads (room -> menu).
// Root causes (disasm-verified):
//  1) Account.Awake @0x2003320 early-exits while the init-flag byte is 0:
//     no Instance publish, no DontDestroyOnLoad. Our cold-start pump may
//     publish such a scene instance manually, but DDOL was never applied,
//     so it dies when the menu scene unloads into a room.
//  2) The fresh instance on menu return has CombinedInfo payload
//     (field+40, written by the CombinedInfo handler @0x200702C after a
//     real login) == NULL, and Account.OnStart @0x2009074 returns early
//     because the PlayFab session is still alive -> payload is never
//     restored -> MainMenuUI.Start leaves PlayFabID text empty and
//     SetPlayFabConnect hides the connect icon ("account gone").
static bool _Acct73_IsFakeNull(void* o)
{
    if (o == NULL) return true;
    // Object.op_Equality(Object, Object) @0x4541F3C (Unity fake-null aware)
    return ((bool (*)(void*, void*, void*))(libaddress + _RelOff(0xC2B2AE3D2380F473ULL)))(o, NULL, NULL);
}
static void* _Acct73_PayloadOf(void* inst)
{
    return (inst != NULL) ? *(void**)((char*)inst + 40) : NULL; // field_0x28 CombinedInfo payload
}
static void _Acct73_Transplant(void* dst, void* src)
{
    if (dst == NULL || src == NULL || dst == src) return;
    if (_Acct73_PayloadOf(dst) != NULL || _Acct73_PayloadOf(src) == NULL) return;
    *(void**)((char*)dst + 40) = _Acct73_PayloadOf(src);
    LOGI("[Fix42] Acct73 transplanted CombinedInfo payload %p -> %p", src, dst);
}
static void _Acct73_DDOL(void* inst)
{
    if (inst == NULL) return;
    void* go = ((void* (*)(void*, void*))(libaddress + _RelOff(0xC2B2AE3D23873307ULL)))(inst, NULL); // Component.get_gameObject
    if (go != NULL && !_Acct73_IsFakeNull(go))
        ((void (*)(void*, void*))(libaddress + _RelOff(0xC2B2AE3D2380B65FULL)))(go, NULL); // Object.DontDestroyOnLoad
}
// Like OctoTryPublishInstance but also overwrites a destroyed (fake-null)
// slot value; OctoTryPublishInstance only writes when the slot is raw NULL.
static bool _Acct73_PublishForce(void* inst)
{
    if (inst == NULL) return false;
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = OctoGuardFaultHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGSEGV, &sa, &oldSegv);
    sigaction(SIGBUS, &sa, &oldBus);
    g_octoGuardActive = true;
    volatile bool ok73 = false;
    if (sigsetjmp(g_octoGuardJmp, 1) == 0)
    {
        void** ppA = *(void***)(libaddress + _RelOff(0xC2B2AE3D237CBCFFULL));
        ((void (*)(void*))(libaddress + _RelOff(0xC2B2AE3D260E4333ULL)))(ppA); // game class fixup helper
        Il2CppClass* klsA = ppA ? *(Il2CppClass**)ppA : NULL;
        void** sfA = klsA ? *(void***)((char*)klsA + 184) : NULL;
        if (sfA != NULL && _Acct73_IsFakeNull(*sfA))
        {
            *sfA = inst;
            ok73 = true;
        }
    }
    else
        LOGI("[Fix42] Acct73 publish FAULTED (isolated)");
    g_octoGuardActive = false;
    sigaction(SIGSEGV, &oldSegv, NULL);
    sigaction(SIGBUS, &oldBus, NULL);
    return ok73;
}
static void (*g_orig_AcctAwake)(void*, void*);
static void _DiagAcctAwake(void* th, void* mi)
{
    g_lastAccountThis = th;
    void* oldInst73 = OctoReadAccountInstanceStatic(); // [repack73] capture BEFORE orig overwrites the slot
    LOGI("[OctoHook] Account.Awake enter this=%p (captured) flagByte=%d instanceStatic=%p",
         th, OctoReadInitFlagByte(), oldInst73);
    g_orig_AcctAwake(th, mi);
    LOGI("[OctoHook] Account.Awake exit");
    // [repack73] if orig early-exited (init flag was 0) the slot is still
    // null/destroyed: publish this instance ourselves so later code finds it.
    void* curInst73 = OctoReadAccountInstanceStatic();
    if (th != NULL && _Acct73_IsFakeNull(curInst73))
    {
        if (_Acct73_PublishForce(th))
        {
            curInst73 = th;
            LOGI("[Fix42] Acct73 published Awake instance %p (slot was fake-null)", th);
        }
    }
    if (th != NULL && curInst73 == th) // this is the surviving singleton
    {
        _Acct73_DDOL(th); // ensure it survives scene unloads (room <-> menu)
        if (oldInst73 != NULL && oldInst73 != th)
            _Acct73_Transplant(th, oldInst73); // restore CombinedInfo payload
        if (_Acct73_PayloadOf(th) != NULL)
            g_acctPayloadSrc73 = th;
    }
    OctoRunPendingForceGuest("AcctAwake"); // [repack68] main-thread auto pump
}
static void (*g_orig_AcctOnStart)(void*, void*);
static void _DiagAcctOnStart(void* th, void* mi)
{
    g_lastAccountThis = th;
    if (th != NULL && th == g_acctOnStartRanFor) // [repack69] our Awake-pump manual OnStart + Unity's own call = same instance twice
    {
        LOGI("[OctoHook] Account.OnStart DUPLICATE for this=%p skipped", th);
        return;
    }
    LOGI("[OctoHook] Account.OnStart enter this=%p flagByte=%d instanceStatic=%p",
         th, OctoReadInitFlagByte(), OctoReadAccountInstanceStatic());
    g_orig_AcctOnStart(th, mi);
    // [repack69] mark only after successful completion: if orig faulted /
    // longjmped out, flags stay clear and Unity's call (or a pump) retries.
    g_acctOnStartRan = true;
    g_acctOnStartRanFor = th;
    if (_Acct73_PayloadOf(th) != NULL) // [repack73] remember payload source for transplant
        g_acctPayloadSrc73 = th;
    LOGI("[OctoHook] Account.OnStart exit");
}
static void (*g_orig_AcctLoginProvider)(void*, int, void*);
static void _DiagAcctLoginProvider(void* th, int provider, void* mi)
{
    // OctoHook fix: provider 1 = GooglePlayGames (fails on a resigned APK),
    // provider 3 (stored login type B) is a no-op in the game dispatcher --
    // the guest login never ran, so no PlayFabId/session were ever created.
    // Force the PlayFab Android-device guest login (2) for every call.
    if (provider != 2)
    {
        LOGI("[OctoHook] Account.LoginProvider force %d -> 2 (Android guest)", provider);
        provider = 2;
    }
    else
    {
        LOGI("[OctoHook] Account.LoginProvider provider=2 (Android guest)");
    }
    g_orig_AcctLoginProvider(th, provider, mi);
    LOGI("[OctoHook] Account.LoginProvider exit provider=%d", provider);
}
static void (*g_orig_AcctLoginAndroid)(void*, void*);
static void _DiagAcctLoginAndroid(void* th, void* mi)
{
    LOGI("[OctoHook] Account.LoginAndroid (PlayFab guest) enter this=%p", th);
    g_orig_AcctLoginAndroid(th, mi);
    LOGI("[OctoHook] Account.LoginAndroid exit");
}
static bool (*g_orig_IsClientLoggedIn)(void*);
// [repack69] PlayFab session getter for the guest pump guard. Direct orig
// call (not the hook) to avoid re-entering _DiagIsClientLoggedIn.
static bool OctoPlayFabLoggedIn()
{
    return (g_orig_IsClientLoggedIn != NULL) ? g_orig_IsClientLoggedIn(NULL) : false;
}
static bool _DiagIsClientLoggedIn(void* mi)
{
    bool r = g_orig_IsClientLoggedIn(mi);
    static std::atomic<int> n{0};
    static int lastLogged = -1;
    int lc = n.fetch_add(1);
    if (lc < 40 || (int)r != lastLogged) LOGI("[OctoHook] PlayFab IsClientLoggedIn=%d", (int)r);
    lastLogged = (int)r;
    // repack26: timed post-login stage dumps at +1/+3/+6/+12/+25s after the
    // session becomes valid (recordings kept ending at the login-result
    // second; these show which stage the flow reached even in a short tail)
    static int64_t loginAtMs = 0;
    static int dumpStage = 0;
    int64_t nowMs = (int64_t)std::chrono::duration_cast<std::chrono::milliseconds>(
        std::chrono::steady_clock::now().time_since_epoch()).count();
    if (r && loginAtMs == 0)
    {
        loginAtMs = nowMs;
        LOGI("[OctoHook] post-login watcher armed (IsClientLoggedIn=1)");
    }
    if (loginAtMs != 0)
    {
        static const int thresholds[5] = {1000, 3000, 6000, 12000, 25000};
        if (dumpStage < 5 && nowMs - loginAtMs >= thresholds[dumpStage])
        {
            LOGI("[OctoHook] post-login +%dms: loggedIn=%d combinedInfoAPI=%d combinedInfoHandler=%d photonTokenAPI=%d photonTokenHandler=%d photonConnect=%d",
                 thresholds[dumpStage], (int)r,
                 (int)g_stageCombinedInfoApi.load(), (int)g_stageCombinedInfoHandler.load(),
                 (int)g_stagePhotonTokenApi.load(), (int)g_stagePhotonTokenHandler.load(),
                 (int)g_stagePhotonConnect.load());
            dumpStage++;
        }
    }
    _FixConnectWatchdog42("IsClientLoggedIn"); // [repack69] frequent main-thread tick
    OctoRunPendingForceGuest("IsClientLoggedIn"); // repack20: main-thread pump
    return r;
}

// ---- OctoHook repack13 diag: login outcome handlers ----
// Static PlayFab callback targets in the account class. Whichever fires (and
// what it carries) tells us whether the server answered the guest login.
#define OCTO_LOGINRESULT_HOOK(NAME)     static void (*g_orig_##NAME)(void*, void*);     static void _Diag_##NAME(void* arg, void* mi)     {         if (arg != NULL)         {             Il2CppString* pfid = *(Il2CppString**)((char*)arg + 0x50);             Il2CppString* ticket = *(Il2CppString**)((char*)arg + 0x58);             LOGI("[OctoHook] LoginResult handler " #NAME " PlayFabId=%s newly=%d ticketLen=%d",                  pfid ? to_string(pfid).c_str() : "<null>",                  (int)*(bool*)((char*)arg + 0x48),                  ticket ? (int)to_string(ticket).size() : -1);         }         else             LOGI("[OctoHook] LoginResult handler " #NAME " arg=null");         g_orig_##NAME(arg, mi); LOGI("[OctoHook] LoginResult handler " #NAME " exit"); }
OCTO_LOGINRESULT_HOOK(LR4518)
OCTO_LOGINRESULT_HOOK(LR4DE8)
OCTO_LOGINRESULT_HOOK(LR5770)
OCTO_LOGINRESULT_HOOK(LR5FF0)
OCTO_LOGINRESULT_HOOK(LR45A4)
OCTO_LOGINRESULT_HOOK(LRA3B8)

#define OCTO_PLAYFABERROR_HOOK(NAME)     static void (*g_orig_##NAME)(void*, void*);     static void _Diag_##NAME(void* arg, void* mi)     {         if (arg != NULL)         {             Il2CppString* ep = *(Il2CppString**)((char*)arg + 0x10);             Il2CppString* msg = *(Il2CppString**)((char*)arg + 0x30);             LOGI("[OctoHook] PlayFabError handler " #NAME " endpoint=%s http=%d err=%d msg=%s",                  ep ? to_string(ep).c_str() : "<null>",                  (int)*(int*)((char*)arg + 0x18),                  (int)*(int*)((char*)arg + 0x28),                  msg ? to_string(msg).c_str() : "<null>");         }         else             LOGI("[OctoHook] PlayFabError handler " #NAME " arg=null");         g_orig_##NAME(arg, mi);     }
OCTO_PLAYFABERROR_HOOK(PE5984)
OCTO_PLAYFABERROR_HOOK(PE9AC4)

static void (*g_orig_SetTitleId)(void*, void*);
static void _DiagSetTitleId(void* v, void* mi)
{
    LOGI("[OctoHook] PlayFabSettings.TitleId set -> %s", v ? to_string((Il2CppString*)v).c_str() : "<null>");
    g_orig_SetTitleId(v, mi);
}

static void (*g_orig_GoogleLogin)(void*);
static void _DiagGoogleLogin(void* mi)
{
    LOGI("[OctoHook] Google login path (0x2007D08) called!");
    g_orig_GoogleLogin(mi);
}

// ---- OctoHook repack25 diag: post-login stages (login itself now works:
// real PlayFabId/session at 11:09:27 in ssb2_log-3, then UI stuck on
// "connecting"). Trace each stage: SetPlayFabConnect -> CombinedInfo API ->
// CombinedInfo handler -> PhotonToken API -> PhotonToken handler(token) ->
// Photon ConnectUsingSettings (already logged by _PhotonNetwork_ConnectUsingSettings).
// repack27: capture Unity LogException (type + ToString) — the repack26
// post-login hang produced no ModMenu lines after SetPlayFabConnect,
// consistent with a managed exception in the login-result handler being
// swallowed by the PlayFab callback invoker (visible only in Unity log).
static void (*g_orig_DebugLogException)(void*, void*);
// repack29: flight recorder on game methods LR45A4 calls after
// SetPlayFabConnect returns (disasm-verified BL sites in 0x20045A4 body).
// The last-entered method without an exit is where the NRE happens.
// Generic GP-arg passthrough; only used on void GP-arg methods (no
// struct returns, no float args — MonoBehaviour.Invoke excluded).
static std::atomic<int> g_frSeq{0};
static std::atomic<int> g_frLastEnterSeq{0};
static const char* g_frLastEnter = NULL;
static const char* g_frLastExit = NULL;
typedef void* (*OctoFrFn)(void*, void*, void*, void*, void*, void*);
#define OCTO_FR_HOOK(NAME) \
    static OctoFrFn g_orig_fr_##NAME = NULL; \
    static void* _Diag_fr_##NAME(void* a0, void* a1, void* a2, void* a3, void* a4, void* a5) \
    { \
        int sq = g_frSeq.fetch_add(1) + 1; \
        g_frLastEnter = #NAME; \
        g_frLastEnterSeq.store(sq); \
        LOGI("[OctoHook] FR#%d enter %s a0=%p", sq, #NAME, a0); \
        void* r = g_orig_fr_##NAME(a0, a1, a2, a3, a4, a5); \
        g_frSeq.fetch_add(1); \
        g_frLastExit = #NAME; \
        LOGI("[OctoHook] FR#%d exit %s ret=%p", sq, #NAME, r); \
        return r; \
    }
OCTO_FR_HOOK(m670C)
OCTO_FR_HOOK(m24E4C80)
OCTO_FR_HOOK(OnPlayTutorial)
OCTO_FR_HOOK(m24E480C)
OCTO_FR_HOOK(m20067B4)
OCTO_FR_HOOK(ReportEvent)
OCTO_FR_HOOK(SetString)
OCTO_FR_HOOK(CheckTasks)
OCTO_FR_HOOK(LoadInventory)
OCTO_FR_HOOK(m2006E08)
OCTO_FR_HOOK(m2126A6C)
OCTO_FR_HOOK(m256D640)
OCTO_FR_HOOK(ObscuredToString)
OCTO_FR_HOOK(PhotonGetVersion)
OCTO_FR_HOOK(SetAuthValues)
OCTO_FR_HOOK(m256F644)

// repack31: typed MonoBehaviour.Invoke hook (float delay travels in s0, so
// it needs a correctly-typed signature, unlike the generic FR hooks).
// LR45A4 schedules a delayed method on the account instance at 1.0s
// (@0x2004BA0) — log its name and delay.
static void (*g_orig_fr_Invoke)(void*, Il2CppString*, float, void*);
static void _Diag_fr_Invoke(void* th, Il2CppString* mname, float delay, void* mi)
{
    int sq = g_frSeq.fetch_add(1) + 1;
    g_frLastEnter = "Invoke";
    g_frLastEnterSeq.store(sq);
    LOGI("[OctoHook] FR#%d enter Invoke this=%p method=%s delay=%.3f", sq, th,
         mname ? to_string(mname).c_str() : "<null>", (double)delay);
    g_orig_fr_Invoke(th, mname, delay, mi);
    g_frSeq.fetch_add(1);
    g_frLastExit = "Invoke";
    LOGI("[OctoHook] FR#%d exit Invoke", sq);
}

// repack32: find a method by name on ONE class. Name-only match:
// the parameters_count read from this MethodInfo layout proved
// unreliable (ssb2_log-10: ToString/get_StackTrace/get_Message all
// "NOT FOUND" despite existing on System.Exception).
static const MethodInfo* OctoFindMethodByName(Il2CppClass* kc, const char* mname)
{
    if (kc == NULL || mname == NULL || API::il2cpp_class_get_methods == NULL) return NULL;
    void* iter = NULL;
    const MethodInfo* mm;
    int guardN = 0;
    while ((mm = API::il2cpp_class_get_methods(kc, &iter)) != NULL && ++guardN < 1024)
    {
        if (mm->name != NULL && strcmp(mm->name, mname) == 0) return mm;
    }
    return NULL;
}
static Il2CppClass* OctoGetExceptionClassFallback(Il2CppClass* kls)
{
    (void)kls;
    // repack34: il2cpp_class_get_image/from_name/get_parent are ALL NULL
    // in this build (ssb2_log-12 exc apis line). Use the lib:: class
    // finder (domain assemblies scan — proven working) instead.
    if (API::il2cpp_domain_get == NULL) return NULL;
    Il2CppDomain* dom = API::il2cpp_domain_get();
    if (dom == NULL) return NULL;
    return lib::il2cpp_find_class(dom, "System", "Exception");
}
// repack31: invoke a parameterless string method declared on the
// exception class or any parent (ToString/get_StackTrace/get_Message live
// on System.Exception). Returns "" on failure, with a diagnostic line.
static std::string OctoInvokeOnExceptionStr(void* exc, Il2CppClass* kls, const char* mname)
{
    if (exc == NULL || kls == NULL || API::il2cpp_runtime_invoke == NULL) return "";
    Il2CppClass* kc = kls;
    int depth = 0;
    while (kc != NULL && depth++ < 6)
    {
        const MethodInfo* mm = OctoFindMethodByName(kc, mname);
        if (mm != NULL)
        {
            const char* dn = "?";
            if (API::il2cpp_class_get_name != NULL)
            {
                const char* n2 = API::il2cpp_class_get_name(kc);
                if (n2 != NULL) dn = n2;
            }
            void* params[1] = {0};
            Il2CppException* e2 = NULL;
            Il2CppObject* r = API::il2cpp_runtime_invoke(mm, (Il2CppObject*)exc, params, &e2);
            if (r != NULL && e2 == NULL) return to_string((Il2CppString*)r);
            LOGI("[OctoHook]   exc %s (declared on %s) invoke ret=%p raised=%d", mname, dn, (void*)r, e2 != NULL ? 1 : 0);
            return "";
        }
        if (API::il2cpp_class_get_parent == NULL) break;
        Il2CppClass* par = API::il2cpp_class_get_parent(kc);
        if (par == NULL || par == kc) break;
        kc = par;
    }
    Il2CppClass* excCls = OctoGetExceptionClassFallback(kls);
    if (excCls != NULL)
    {
        const MethodInfo* mm = OctoFindMethodByName(excCls, mname);
        if (mm != NULL)
        {
            void* params[1] = {0};
            Il2CppException* e2 = NULL;
            Il2CppObject* r = API::il2cpp_runtime_invoke(mm, (Il2CppObject*)exc, params, &e2);
            if (r != NULL && e2 == NULL) return to_string((Il2CppString*)r);
            LOGI("[OctoHook]   exc %s (Exception fallback) invoke ret=%p raised=%d", mname, (void*)r, e2 != NULL ? 1 : 0);
            return "";
        }
    }
    LOGI("[OctoHook]   exc %s NOT FOUND (chain+fallback)", mname);
    return "";
}

static void _DiagDebugLogException(void* exc, void* ctxObj)
{
    static std::atomic<int> lexN{0};
    if (exc != NULL && lexN.fetch_add(1) < 60)
    {
        const char* kn = "?";
        Il2CppClass* kls = *(Il2CppClass**)exc;
        if (kls != NULL && API::il2cpp_class_get_name != NULL)
        {
            const char* cn = API::il2cpp_class_get_name(kls);
            if (cn != NULL) kn = cn;
        }
        static bool excApisLogged = false;
        if (!excApisLogged)
        {
            excApisLogged = true;
            LOGI("[OctoHook] exc apis: get_parent=%p get_image=%p from_name=%p class_from_type=%p type_get_class=%p is_subclass=%p",
                 (void*)API::il2cpp_class_get_parent, (void*)API::il2cpp_class_get_image,
                 (void*)API::il2cpp_class_from_name, (void*)API::il2cpp_class_from_type,
                 (void*)API::il2cpp_type_get_class_or_element_class, (void*)API::il2cpp_class_is_subclass_of);
        }
        std::string msg = OctoInvokeOnExceptionStr(exc, kls, "ToString");
        if (msg.empty())
        {
            std::string st = OctoInvokeOnExceptionStr(exc, kls, "get_StackTrace");
            if (!st.empty()) msg = "[stacktrace] " + st;
        }
        if (msg.empty())
        {
            std::string mm2 = OctoInvokeOnExceptionStr(exc, kls, "get_Message");
            if (!mm2.empty()) msg = "[message] " + mm2;
        }
        if (msg.size() > 1100) msg.resize(1100);
        LOGI("[OctoHook] Unity LogException type=%s msg=%s", kn, msg.c_str());
        LOGI("[OctoHook]   flight: seq=%d lastEnter=%s@%d lastExit=%s instanceStatic=%p flagByte=%d",
             (int)g_frSeq.load(), g_frLastEnter ? g_frLastEnter : "-",
             (int)g_frLastEnterSeq.load(), g_frLastExit ? g_frLastExit : "-",
             OctoReadAccountInstanceStatic(), OctoReadInitFlagByte());
        // repack32: dump Exception string fields; parent walk first, then
        // System.Exception via image/name fallback if nothing matched.
        if (kls != NULL && API::il2cpp_class_get_fields != NULL)
        {
            int excFieldsFound = 0;
            auto dumpFieldsOf = [&](Il2CppClass* kc) {
                void* fiter = NULL;
                const FieldInfo* ff;
                int fguard = 0;
                while ((ff = API::il2cpp_class_get_fields(kc, &fiter)) != NULL && ++fguard < 256)
                {
                    if (ff->name == NULL || ff->offset < 0x10) continue;
                    if (!contains_ci(ff->name, "stack") && !contains_ci(ff->name, "message")) continue;
                    excFieldsFound++;
                    void* fv = *(void**)((char*)exc + ff->offset);
                    LOGI("[OctoHook]   exc field %s off=0x%x ptr=%p", ff->name, ff->offset, fv);
                    if (fv == NULL) continue;
                    std::string fstr = to_string((Il2CppString*)fv);
                    if (fstr.size() > 600) fstr.resize(600);
                    LOGI("[OctoHook]   exc field %s = %s", ff->name, fstr.c_str());
                }
            };
            Il2CppClass* kc = kls;
            int depth = 0;
            while (kc != NULL && depth++ < 5)
            {
                dumpFieldsOf(kc);
                if (API::il2cpp_class_get_parent == NULL) break;
                Il2CppClass* parent = API::il2cpp_class_get_parent(kc);
                if (parent == NULL || parent == kc) break;
                kc = parent;
            }
            if (excFieldsFound == 0)
            {
                Il2CppClass* excCls = OctoGetExceptionClassFallback(kls);
                if (excCls != NULL) dumpFieldsOf(excCls);
            }
        }
    }
    g_orig_DebugLogException(exc, ctxObj);
}

static void (*g_orig_SetPlayFabConnect)(void*, void*);
static void _DiagSetPlayFabConnect(void* th, void* mi)
{
    LOGI("[OctoHook] bl_MainMenuUI.SetPlayFabConnect enter this=%p", th);
    g_orig_SetPlayFabConnect(th, mi);
    LOGI("[OctoHook] bl_MainMenuUI.SetPlayFabConnect exit");
}
static void (*g_orig_PlayFabGetCombinedInfo)(void*, void*, void*, void*, void*, void*);
static void _DiagPlayFabGetCombinedInfo(void* req, void* resCb, void* errCb, void* custom, void* extra, void* mi)
{
    g_stageCombinedInfoApi = true;
    LOGI("[OctoHook] PlayFab GetPlayerCombinedInfo API enter req=%p", req);
    g_orig_PlayFabGetCombinedInfo(req, resCb, errCb, custom, extra, mi);
    LOGI("[OctoHook] PlayFab GetPlayerCombinedInfo API exit (async)");
}
static void _DiagPlayFabGetPhotonToken(void* req, void* resCb, void* errCb, void* custom, void* extra, void* mi)
{
    g_stagePhotonTokenApi = true;
    g_savedPhotonTokenReq42 = req; g_savedPhotonTokenResCb42 = resCb; g_savedPhotonTokenErrCb42 = errCb;
    g_savedPhotonTokenCustom42 = custom; g_savedPhotonTokenExtra42 = extra; g_savedPhotonTokenMi42 = mi; // repack51
    LOGI("[OctoHook] PlayFab GetPhotonAuthenticationToken API enter req=%p", req);
    g_orig_PlayFabGetPhotonToken(req, resCb, errCb, custom, extra, mi);
    LOGI("[OctoHook] PlayFab GetPhotonAuthenticationToken API exit (async)");
}
static void (*g_orig_PhotonTokenResult)(void*, void*, void*);
static void _DiagPhotonTokenResult(void* th, void* arg, void* mi)
{
    Il2CppString* tok = arg ? *(Il2CppString**)((char*)arg + 0x20) : NULL; // PhotonCustomAuthenticationToken
    g_stagePhotonTokenHandler = true;
    LOGI("[OctoHook] PhotonToken result handler this=%p tokenLen=%d token=[%.200s]", th, tok ? (int)to_string(tok).size() : -1, tok ? to_string(tok).c_str() : "<null>");
    if (tok != NULL) { g_photonTokenSaved42 = tok; g_photonTokenText42 = to_string(tok); g_tokenTime42 = std::chrono::steady_clock::now(); g_authTryJwe42 = false; g_tokenConsumed42 = false; g_wasConnected42 = false; } // repack51 fresh token; repack56 clear consumed; [repack71] owned text copy
    { // repack50: holder AV BEFORE handler Updates (template present?)
        void* hkls = *(void**)*(void**)(libaddress + _RelOff(0xC2B2AE3D237C717FULL));
        void* hsf = hkls ? *(void**)((char*)hkls + 184) : NULL;
        void* hav = hsf ? *(void**)((char*)hsf + 8) : NULL;
        LOGI("[OctoHook] PhotonToken holderAtEntry gateByte=%d", hsf ? (int)*(uint8_t*)hsf : -1);
        _LogAuthValues42(hav, "holderAtEntry");
    }
    g_orig_PhotonTokenResult(th, arg, mi);
    _FixAuthValues42("atHandler"); // repack46
    g_tokenRefreshInProgress42 = false; // repack51
    if (g_pendingRetry42) // repack51: connect was aborted for refresh -> retry now
    {
        g_pendingRetry42 = false;
        LOGI("[Fix] fresh token received -> retrying Photon worker");
        bool alreadyConn69 = ((bool (*)(void*))(libaddress + _RelOff(0xC2B2AE3D24164FCFULL)))(NULL); // [repack69] get_IsConnected
        if (alreadyConn69)
            LOGI("[Fix] retry skipped: already connected (fresh token kept for next entry)");
        else if (g_orig_PhotonWorker != NULL && g_savedWorkerTh42 != NULL)
            g_orig_PhotonWorker(g_savedWorkerTh42, g_savedWorkerMi42);
        else LOGI("[Fix] retry worker unavailable orig=%p th=%p", (void*)g_orig_PhotonWorker, g_savedWorkerTh42);
    }
    LOGI("[OctoHook] PhotonToken result handler exit");
}

static void (*g_orig_CombinedInfo)(void*, void*);
static void _DiagCombinedInfo(void* arg, void* mi)
{
    g_stageCombinedInfoHandler = true;
    LOGI("[OctoHook] GetPlayerCombinedInfoResult handler arg=%p payload=%p", arg,
         arg ? *(void**)((char*)arg + 0x20) : NULL);
    {
        // repack32: handler tail (after CheckTasks) dereferences
        // payload+40 -> +40 -> +72 and the LoadInventory singleton
        // (slot 0x4A89000+1272 sf0). Log the chain before orig runs.
        void* payload = arg ? *(void**)((char*)arg + 0x20) : NULL;
        void* p40 = OctoPtrPlausible(payload) ? *(void**)((char*)payload + 40) : NULL;
        void* p40b = OctoPtrPlausible(p40) ? *(void**)((char*)p40 + 40) : NULL;
        void* s72 = OctoPtrPlausible(p40b) ? *(void**)((char*)p40b + 72) : NULL;
        void** ppL = *(void***)(libaddress + _RelOff(0xC2B2AE3D237C7B4FULL) + 1272);
        void* rawL = OctoPtrPlausible(ppL) ? *ppL : NULL;
        Il2CppClass* kL = OctoPtrPlausible(rawL) ? (Il2CppClass*)rawL : NULL;
        void* sfL = kL ? *(void**)((char*)kL + 184) : NULL;
        void* sf0L = OctoPtrPlausible(sfL) ? *(void**)sfL : NULL;
        LOGI("[OctoHook] CI diag payload=%p +40=%p +40/+40=%p +72=%p | loadinv P=%p raw=%p sf=%p sf0=%p",
             payload, p40, p40b, s72, (void*)ppL, rawL, sfL, sf0L);
        // repack35: pp+40 theory disproven (ssb2_log-13 stack: NRE in
        // bl_PlayDataBasse.ClearAllCatalogs <- LoadInventory; handler itself
        // passed CheckTasks and entered LoadInventory). Auto-create removed;
        // loadinv field-init in OctoCreateInstanceForFieldType handles it.
    }
    g_orig_CombinedInfo(arg, mi);
    LOGI("[OctoHook] GetPlayerCombinedInfoResult handler exit");
}

// ---- OctoHook repack18 diag: who is wired to the pressed button? ----
// UnityEvent.Invoke 0x45551B4: dump runtime listeners (InvokableCall.Delegate
// @+0x10; delegate _target @+0x10, _methodPtr @+0x18) and scene-persistent
// listeners (PersistentCallGroup.m_Calls @+0x10; PersistentCall m_Target
// @+0x10, m_MethodName @+0x20). Pressing Guest (Mobile) must fire this if the
// button is wired at all.
// ---- OctoHook repack18 diag: Button.Press listener dump ----
// repack16/17 hooked UnityEvent.Invoke, which also fires for internal events
// during menu load; reading listener fields blindly crashed startup. Instead
// hook UGUI Button.Press (fires ONLY on user press): m_OnClick @+0x100.
// Listener dump is klass-checked (InvokableCall / UnityAction /
// PersistentCall) and fault-guarded (sigsetjmp) so bad fields can never
// crash the game.
static Il2CppClass* g_InvokableCallClass = NULL;
static sigjmp_buf g_btnJmp;
static volatile bool g_btnGuardActive = false;
static void OctoButtonFaultHandler(int sig)
{
    if (g_btnGuardActive)
        siglongjmp(g_btnJmp, 1);
    signal(sig, SIG_DFL);
    raise(sig);
}

// ---- OctoHook repack20: stepwise safe listener dump ----
// repack19 faulted inside the dump: blind dereferences (list items, klass
// name via _FixKlassName) on possibly-bogus pointers aborted the whole
// dump via the fault guard, and the delegate offsets were Mono-style
// (target@+0x10/methodPtr@+0x18) while IL2CPP System.Delegate is
// method_ptr@+0x10, m_target@+0x20 (verified in the 1.9.66 dump).
// Now: every pointer is validated against /proc/self/maps readable
// ranges before dereferencing, each step is logged (so the fault guard
// message plus the last step line pinpoint any remaining bad read),
// and the sigsetjmp guard remains as backstop.
struct OctoMemRange { uintptr_t lo, hi; };
static std::vector<OctoMemRange> OctoReadableRanges()
{
    std::vector<OctoMemRange> out;
    FILE* fp = fopen("/proc/self/maps", "r");
    if (fp == NULL) return out;
    char line[512];
    while (fgets(line, sizeof(line), fp) != NULL)
    {
        unsigned long lo = 0, hi = 0;
        char perms[8] = {0};
        if (sscanf(line, "%lx-%lx %7s", &lo, &hi, perms) == 3 && perms[0] == 'r' && hi > lo)
            out.push_back({(uintptr_t)lo, (uintptr_t)hi});
    }
    fclose(fp);
    return out;
}
static bool OctoInRanges(uintptr_t addr, size_t len, const std::vector<OctoMemRange>& ranges)
{
    if (addr == 0 || len == 0 || addr + len < addr) return false;
    for (auto &r : ranges)
        if (addr >= r.lo && addr + len <= r.hi) return true;
    return false;
}
static bool OctoSafeReadPtr(void* obj, int off, void** out, const std::vector<OctoMemRange>& ranges)
{
    uintptr_t addr = (uintptr_t)obj + (uintptr_t)off;
    if (!OctoInRanges(addr, 8, ranges)) return false;
    *out = *(void**)addr;
    return true;
}
static std::string OctoSafeKlassName(void* obj, const std::vector<OctoMemRange>& ranges)
{
    void* kls = NULL;
    if (!OctoSafeReadPtr(obj, 0, &kls, ranges) || kls == NULL) return "<noklass>";
    uintptr_t nameAddr = (uintptr_t)kls + offsetof(Il2CppClass, name);
    if (!OctoInRanges(nameAddr, 8, ranges)) return "<badklass>";
    const char* nm = *(const char**)nameAddr;
    if (nm == NULL) return "<noname>";
    std::string str;
    for (int i = 0; i < 96; i++)
    {
        if (!OctoInRanges((uintptr_t)nm + i, 1, ranges)) { str += "<trunc>"; break; }
        char c = nm[i];
        if (c == '\0') break;
        str += c;
    }
    return str;
}
static std::string OctoSafeIl2CppString(void* strObj, const std::vector<OctoMemRange>& ranges)
{
    if (strObj == NULL) return "<null>";
    uintptr_t addr = (uintptr_t)strObj;
    if (!OctoInRanges(addr + 0x10, 4, ranges)) return "<badstr>";
    int32_t len = *(int32_t*)(addr + 0x10); // Il2CppString: length @+0x10, chars @+0x14
    if (len < 0 || len > 4096) return "<badlen>";
    if (!OctoInRanges(addr + 0x14, (size_t)len * 2, ranges)) return "<badchars>";
    const uint16_t* ch = (const uint16_t*)(addr + 0x14);
    std::string str;
    for (int32_t i = 0; i < len; i++)
        str += (ch[i] < 128) ? (char)ch[i] : '?';
    return str;
}

static void OctoDumpUnityEventListeners(void* ev)
{
    std::vector<OctoMemRange> ranges = OctoReadableRanges();
    LOGI("[OctoHook]   readable ranges=%zu", ranges.size());
    void* evKlass = NULL;
    OctoSafeReadPtr(ev, 0, &evKlass, ranges);
    LOGI("[OctoHook]   event=%p klass=%p/%s", ev, evKlass, OctoSafeKlassName(ev, ranges).c_str());
    void* calls = NULL;
    void* pGroup = NULL;
    if (!OctoSafeReadPtr(ev, 0x10, &calls, ranges)) { LOGI("[OctoHook]   m_Calls unreadable"); return; }
    OctoSafeReadPtr(ev, 0x18, &pGroup, ranges);
    LOGI("[OctoHook]   m_Calls=%p pGroup=%p", calls, pGroup);
    if (calls != NULL)
    {
        void* lists[2] = {NULL, NULL};
        OctoSafeReadPtr(calls, 0x10, &lists[0], ranges); // m_PersistentCalls
        OctoSafeReadPtr(calls, 0x18, &lists[1], ranges); // m_RuntimeCalls
        const char* names[2] = { "pers", "run" };
        for (int li = 0; li < 2; li++)
        {
            void* lst = lists[li];
            LOGI("[OctoHook]   %s list=%p", names[li], lst);
            if (lst == NULL) continue;
            void* items = NULL;
            if (!OctoSafeReadPtr(lst, 0x10, &items, ranges)) { LOGI("[OctoHook]   %s _items unreadable", names[li]); continue; }
            if (!OctoInRanges((uintptr_t)lst + 0x18, 4, ranges)) { LOGI("[OctoHook]   %s _size unreadable", names[li]); continue; }
            int32_t sz = *(int32_t*)((char*)lst + 0x18); // List<T>: _items@+0x10 _size@+0x18
            uint32_t maxlen = 0;
            if (items != NULL && OctoInRanges((uintptr_t)items + 0x18, 8, ranges))
                maxlen = *(uint32_t*)((char*)items + 0x18); // array max_length @+0x18
            int cnt = (sz < 0) ? 0 : (int)sz;
            if (maxlen > 0 && cnt > (int)maxlen) cnt = (int)maxlen;
            if (cnt > 64) cnt = 64;
            LOGI("[OctoHook]   %s size=%d maxlen=%u items=%p (dumping %d)", names[li], sz, maxlen, items, cnt);
            if (items == NULL) continue;
            for (int i = 0; i < cnt; i++)
            {
                uintptr_t ea = (uintptr_t)items + 0x20 + (uintptr_t)i * 8; // array data @+0x20
                if (!OctoInRanges(ea, 8, ranges)) { LOGI("[OctoHook]   %s[%d] element unreadable", names[li], i); break; }
                void* call = *(void**)ea;
                if (call == NULL) { LOGI("[OctoHook]   %s[%d] call=null", names[li], i); continue; }
                void* ck = NULL;
                OctoSafeReadPtr(call, 0, &ck, ranges);
                LOGI("[OctoHook]   %s[%d] call=%p klass=%p/%s", names[li], i, call, ck, OctoSafeKlassName(call, ranges).c_str());
                if (g_InvokableCallClass != NULL && ck != (void*)g_InvokableCallClass)
                    continue;
                void* del = NULL;
                if (!OctoSafeReadPtr(call, 0x10, &del, ranges) || del == NULL)
                {
                    LOGI("[OctoHook]   %s[%d] delegate=null/unreadable", names[li], i);
                    continue;
                }
                void* mptrv = NULL;
                void* target = NULL;
                OctoSafeReadPtr(del, 0x10, &mptrv, ranges); // Delegate.method_ptr @+0x10
                OctoSafeReadPtr(del, 0x20, &target, ranges); // Delegate.m_target @+0x20
                uintptr_t mptr = (uintptr_t)mptrv;
                uintptr_t rva = (mptr >= libaddress) ? mptr - libaddress : 0;
                LOGI("[OctoHook]   %s[%d] delegate=%p/%s target=%p/%s methodPtr=%p methodRVA=0x%lx",
                     names[li], i, del, OctoSafeKlassName(del, ranges).c_str(),
                     target, target ? OctoSafeKlassName(target, ranges).c_str() : "<null>",
                     (void*)mptr, (unsigned long)rva);
            }
        }
    }
    if (pGroup != NULL)
    {
        void* pcalls = NULL;
        OctoSafeReadPtr(pGroup, 0x10, &pcalls, ranges); // PersistentCallGroup.m_Calls
        LOGI("[OctoHook]   persistent list=%p", pcalls);
        if (pcalls != NULL)
        {
            void* items = NULL;
            OctoSafeReadPtr(pcalls, 0x10, &items, ranges);
            if (OctoInRanges((uintptr_t)pcalls + 0x18, 4, ranges) && items != NULL)
            {
                int32_t sz = *(int32_t*)((char*)pcalls + 0x18);
                uint32_t maxlen = 0;
                if (OctoInRanges((uintptr_t)items + 0x18, 8, ranges))
                    maxlen = *(uint32_t*)((char*)items + 0x18);
                int cnt = (sz < 0) ? 0 : (int)sz;
                if (maxlen > 0 && cnt > (int)maxlen) cnt = (int)maxlen;
                if (cnt > 64) cnt = 64;
                LOGI("[OctoHook]   persistent size=%d maxlen=%u items=%p (dumping %d)", sz, maxlen, items, cnt);
                for (int i = 0; i < cnt; i++)
                {
                    uintptr_t ea = (uintptr_t)items + 0x20 + (uintptr_t)i * 8;
                    if (!OctoInRanges(ea, 8, ranges)) { LOGI("[OctoHook]   persistent[%d] element unreadable", i); break; }
                    void* pc = *(void**)ea;
                    if (pc == NULL) { LOGI("[OctoHook]   persistent[%d] call=null", i); continue; }
                    LOGI("[OctoHook]   persistent[%d] call=%p/%s", i, pc, OctoSafeKlassName(pc, ranges).c_str());
                    void* target = NULL;
                    void* mname = NULL;
                    OctoSafeReadPtr(pc, 0x10, &target, ranges); // PersistentCall.m_Target
                    OctoSafeReadPtr(pc, 0x20, &mname, ranges);  // PersistentCall.m_MethodName
                    LOGI("[OctoHook]   persistent[%d] target=%p/%s method=%s", i, target,
                         target ? OctoSafeKlassName(target, ranges).c_str() : "<null>",
                         OctoSafeIl2CppString(mname, ranges).c_str());
                }
            }
        }
    }
    LOGI("[OctoHook]   listener dump done");
}

static void (*g_orig_ButtonPress)(void*, void*);
static void _DiagButtonPress(void* th, void* mi)
{
    static std::atomic<int> n{0};
    int c = n.fetch_add(1);
    if (c < 60 && th != NULL)
    {
        struct sigaction sa, oldSegv, oldBus;
        memset(&sa, 0, sizeof(sa));
        sa.sa_handler = OctoButtonFaultHandler;
        sigemptyset(&sa.sa_mask);
        sa.sa_flags = 0;
        sigaction(SIGSEGV, &sa, &oldSegv);
        sigaction(SIGBUS, &sa, &oldBus);
        g_btnGuardActive = true;
        if (sigsetjmp(g_btnJmp, 1) == 0)
        {
            void* ev = *(void**)((char*)th + 0x100); // Button.m_OnClick @+0x100 (dump-verified)
            LOGI("[OctoHook] Button.Press #%d this=%p onClick=%p", c, th, ev);
            if (ev != NULL)
                OctoDumpUnityEventListeners(ev);
            else
                LOGI("[OctoHook]   onClick is NULL (button not wired in scene?)");
        }
        else
            LOGI("[OctoHook] Button.Press dump aborted by fault guard (last step line above shows the failing read)");
        g_btnGuardActive = false;
        sigaction(SIGSEGV, &oldSegv, NULL);
        sigaction(SIGBUS, &oldBus, NULL);
    }
    g_orig_ButtonPress(th, mi);
    OctoRunPendingForceGuest("Button.Press"); // repack20: main-thread pump (also for press #>=60)
}

// Object.op_Inequality 0x4540540: MainMenuUI.Start gates Account.OnStart on
// it. Log operands to see WHICH object is null (if any) at menu start.
static bool (*g_orig_OpInequality)(void*, void*, void*);
static bool _DiagOpInequality(void* a, void* b, void* mi)
{
    bool r = g_orig_OpInequality(a, b, mi);
    static std::atomic<int> n{0};
    if (n.fetch_add(1) < 30)
        LOGI("[OctoHook] Object.op_Inequality a=%s b=%s -> %d",
             _FixKlassName(a).c_str(), _FixKlassName(b).c_str(), (int)r);
    return r;
}


// ---- v8g diag: parent coroutine (RequestIntegrityTokenCoSSB2) self-hook ----
static bool (*g_orig_ParentMoveNext)(Il2CppObject*, void*);
static bool g_parentHooked = false;
static bool _DiagMoveNextGeneric(Il2CppObject* th, void* mi, bool (*orig)(Il2CppObject*, void*), const char* tag, int* lastState, long* calls)
{
    int stB = th ? *(int*)((char*)th + 16) : -99;
    bool r = orig(th, mi);
    int stA = th ? *(int*)((char*)th + 16) : -99;
    (*calls)++;
    if (th != NULL && (stB != *lastState || stA != *lastState || !r || ((*calls) % 600 == 0)))
    {
        *lastState = stA;
        LOGI("[Fix] %sMoveNext calls=%ld stB=%d stA=%d ret=%d q32=%p/%s q40=%p/%s q48=%p/%s",
             tag, *calls, stB, stA, (int)r,
             *(void**)((char*)th + 32), _FixKlassName(*(void**)((char*)th + 32)).c_str(),
             *(void**)((char*)th + 40), _FixKlassName(*(void**)((char*)th + 40)).c_str(),
             *(void**)((char*)th + 48), _FixKlassName(*(void**)((char*)th + 48)).c_str());
        for (int off = 32; off <= 56; off += 8)
        {
            void* o = *(void**)((char*)th + off);
            if (o != NULL && !g_starterClassName.empty() && _FixKlassName(o) == g_starterClassName)
            {
                _FixLogDecrypts(tag, o);
                Il2CppClass* sk = *(Il2CppClass**)o;
                if (sk != NULL && sk->static_fields != NULL)
                {
                    uint64_t* sf = (uint64_t*)sk->static_fields;
                    LOGI("[Fix] %s starterStatics sf=%p q0=%016llx q8=%016llx q16=%016llx q24=%016llx", tag, sk->static_fields,
                         (unsigned long long)sf[0], (unsigned long long)sf[1], (unsigned long long)sf[2], (unsigned long long)sf[3]);
                }
                break;
            }
        }
    }
    return r;
}
static bool _DiagParentMoveNext(Il2CppObject* th, void* mi)
{
    static int lastState = -9999;
    static long calls = 0;
    return _DiagMoveNextGeneric(th, mi, g_orig_ParentMoveNext, "Parent", &lastState, &calls);
}
static bool (*g_orig_BootMoveNext)(Il2CppObject*, void*);
static bool _DiagBootMoveNext(Il2CppObject* th, void* mi)
{
    static int lastState = -9999;
    static long calls = 0;
    return _DiagMoveNextGeneric(th, mi, g_orig_BootMoveNext, "Boot", &lastState, &calls);
}
static bool g_bootHooked = false;
static Il2CppObject* _DiagBootMethod(void* th, void* mi)
{
    Il2CppObject* r = g_orig_BootMethod(th, mi);
    LOGI("[Fix] BootMethod -> %p klass=%s this=%p/%s", r, _FixKlassName(r).c_str(), th, _FixKlassName(th).c_str());
    if (r != NULL && !g_bootHooked)
    {
        g_bootHooked = true;
        Il2CppClass* kls = *(Il2CppClass**)r;
        if (kls != NULL && kls->name != NULL)
        {
            LOGI("[Fix] bootClass name=%s", kls->name);
            void* iter = NULL; FieldInfo* f;
            while ((f = API::il2cpp_class_get_fields(kls, &iter)) != NULL)
            {
                if (f == NULL || f->name == NULL) continue;
                LOGI("[Fix] boot FIELD %s off=%d tok=%u", f->name, (int)f->offset, (unsigned)f->token);
            }
            void* it2 = NULL; const MethodInfo* m;
            while ((m = API::il2cpp_class_get_methods(kls, &it2)) != NULL)
            {
                if (m == NULL || m->name == NULL) continue;
                LOGI("[Fix] boot METHOD %s rva=0x%lx params=%u", m->name,
                     (unsigned long)((uintptr_t)m->methodPointer - (uintptr_t)libaddress),
                     (unsigned)m->parameters_count);
                if (strcmp(m->name, "MoveNext") == 0 && m->methodPointer != NULL)
                {
                    DobbyHook((void*)m->methodPointer, (void*)&_DiagBootMoveNext, (void**)&g_orig_BootMoveNext);
                    LOGI("[Fix] BootMoveNext hooked orig=%p", g_orig_BootMoveNext);
                }
            }
        }
    }
    return r;
}

static Il2CppObject* (*g_orig_ReqTokCo)(void*, void*);
static Il2CppObject* _DiagReqTokCo(void* th, void* mi)
{
    Il2CppObject* r = g_orig_ReqTokCo(th, mi);
    LOGI("[Fix] ReqTokCo -> %p klass=%s this=%p/%s", r, _FixKlassName(r).c_str(), th, _FixKlassName(th).c_str());
    if (r != NULL && !g_parentHooked)
    {
        g_parentHooked = true;
        Il2CppClass* kls = *(Il2CppClass**)r;
        if (kls != NULL && kls->name != NULL)
        {
            LOGI("[Fix] parentClass name=%s", kls->name);
            void* iter = NULL; FieldInfo* f;
            while ((f = API::il2cpp_class_get_fields(kls, &iter)) != NULL)
            {
                if (f == NULL || f->name == NULL) continue;
                LOGI("[Fix] parent FIELD %s off=%d tok=%u", f->name, (int)f->offset, (unsigned)f->token);
            }
            void* it2 = NULL; const MethodInfo* m;
            while ((m = API::il2cpp_class_get_methods(kls, &it2)) != NULL)
            {
                if (m == NULL || m->name == NULL) continue;
                LOGI("[Fix] parent METHOD %s rva=0x%lx params=%u", m->name,
                     (unsigned long)((uintptr_t)m->methodPointer - (uintptr_t)libaddress),
                     (unsigned)m->parameters_count);
                if (strcmp(m->name, "MoveNext") == 0 && m->methodPointer != NULL)
                {
                    DobbyHook((void*)m->methodPointer, (void*)&_DiagParentMoveNext, (void**)&g_orig_ParentMoveNext);
                    LOGI("[Fix] ParentMoveNext hooked orig=%p", g_orig_ParentMoveNext);
                }
            }
        }
    }
    return r;
}

// ================= [repack74] anti-crack / anti-tamper =================
// Fail-CLOSED only on a definite mismatch; anything that cannot be
// determined on the current device fails OPEN so a legit install never
// bricks itself:
//  1) anti-debug   : TracerPid != 0 in /proc/self/status
//  2) process      : /proc/self/cmdline must be the game package
//  3) self-integrity: FNV-1a64 over our own .so file bytes with the
//     expected-hash slot zeroed (slot patched post-build by pack script)
//  4) APK signature: SHA256 of a v2-signing-block certificate found in an
//     APK next to our .so must match the release key baked below.
static unsigned char _relIntegBlock[40] = "RELINTEGRITY_SLOT_v1_9f27c4a51d" "\0\0\0\0\0\0\0\0"; // 31 magic + 8 hash slot
static const size_t _relIntegSlotOff = 31;
static const unsigned char _relCertSha256[32] = { // debug.keystore release key cert (SHA256 DER)
    0x8D,0x66,0x6A,0x22,0x0C,0xFB,0x39,0x97,0x53,0xE6,0x93,0x52,0xCB,0xBB,0xA2,0xE4,
    0xBC,0x2B,0xEB,0x6B,0x01,0x19,0x67,0x1E,0x7B,0xD3,0x95,0x17,0x7E,0x38,0xA1,0x55 };
static bool _RelReadAll(const char* path, std::vector<unsigned char>& out)
{
    FILE* f = fopen(path, "rb");
    if (f == NULL) return false;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) { fclose(f); return false; }
    out.assign((size_t)sz, 0);
    size_t rd = fread(out.data(), 1, out.size(), f);
    fclose(f);
    return rd == out.size();
}
static uint64_t _RelFnv1a(const unsigned char* p, size_t n)
{
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) { h ^= (uint64_t)p[i]; h *= 1099511628211ULL; }
    return h;
}
// ---- minimal SHA256 (FIPS 180-4) for the signature check ----
struct _RelSha256 {
    uint32_t st[8]; uint64_t len; unsigned char buf[64]; size_t buflen;
    static uint32_t rr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
    void init()
    {
        st[0]=0x6a09e667; st[1]=0xbb67ae85; st[2]=0x3c6ef372; st[3]=0xa54ff53a;
        st[4]=0x510e527f; st[5]=0x9b05688c; st[6]=0x1f83d9ab; st[7]=0x5be0cd19;
        len = 0; buflen = 0;
    }
    void block(const unsigned char* p)
    {
        static const uint32_t K[64] = {
            0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
            0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
            0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
            0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
            0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
            0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
            0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
            0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 };
        uint32_t w[64];
        for (int i = 0; i < 16; i++)
            w[i] = ((uint32_t)p[4*i] << 24) | ((uint32_t)p[4*i+1] << 16) | ((uint32_t)p[4*i+2] << 8) | (uint32_t)p[4*i+3];
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rr(w[i-15],7) ^ rr(w[i-15],18) ^ (w[i-15] >> 3);
            uint32_t s1 = rr(w[i-2],17) ^ rr(w[i-2],19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=st[0],b=st[1],c=st[2],d=st[3],e=st[4],f=st[5],g=st[6],h=st[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rr(e,6) ^ rr(e,11) ^ rr(e,25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rr(a,2) ^ rr(a,13) ^ rr(a,22);
            uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + mj;
            h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        st[0]+=a; st[1]+=b; st[2]+=c; st[3]+=d; st[4]+=e; st[5]+=f; st[6]+=g; st[7]+=h;
    }
    void update(const unsigned char* p, size_t n)
    {
        while (n > 0) {
            size_t take = 64 - buflen;
            if (take > n) take = n;
            memcpy(buf + buflen, p, take);
            buflen += take; p += take; n -= take; len += take;
            if (buflen == 64) { block(buf); buflen = 0; }
        }
    }
    void finish(unsigned char out[32])
    {
        uint64_t bits = len * 8;
        unsigned char b80 = 0x80, b00 = 0x00;
        update(&b80, 1);
        while (buflen != 56) update(&b00, 1);
        unsigned char lb[8];
        for (int i = 0; i < 8; i++) lb[i] = (unsigned char)((bits >> (56 - 8*i)) & 0xff);
        for (int i = 0; i < 8; i++) {
            buf[buflen++] = lb[i];
            if (buflen == 64) { block(buf); buflen = 0; }
        }
        for (int i = 0; i < 8; i++) {
            out[4*i]   = (unsigned char)((st[i] >> 24) & 0xff);
            out[4*i+1] = (unsigned char)((st[i] >> 16) & 0xff);
            out[4*i+2] = (unsigned char)((st[i] >> 8) & 0xff);
            out[4*i+3] = (unsigned char)(st[i] & 0xff);
        }
    }
};
static void _RelSha256Of(const unsigned char* p, size_t n, unsigned char out[32])
{
    _RelSha256 s; s.init(); s.update(p, n); s.finish(out);
}
// ---- end SHA256 ----
static bool _RelTracerAttached()
{
    FILE* f = fopen("/proc/self/status", "r");
    if (f == NULL) return false;
    char line[256];
    bool attached = false;
    while (fgets(line, sizeof(line), f) != NULL) {
        if (strncmp(line, "TracerPid:", 10) == 0) { attached = (atoi(line + 10) != 0); break; }
    }
    fclose(f);
    return attached;
}
static bool _RelProcessOk()
{
    FILE* f = fopen("/proc/self/cmdline", "r");
    if (f == NULL) return true; // fail-open
    char buf[256];
    size_t rd = fread(buf, 1, sizeof(buf) - 1, f);
    fclose(f);
    buf[rd] = 0;
    return strcmp(buf, "com.SimpleSandbox2") == 0;
}
static bool _RelSlotFileOffset(const std::vector<unsigned char>& fileBuf, uintptr_t slotAddr, uintptr_t loadBase, size_t& slotOffOut)
{
    if (fileBuf.size() < 64) return false;
    if (memcmp(fileBuf.data(), "\x7f" "ELF", 4) != 0) return false;
    auto u16 = [&](size_t o) -> uint16_t { return (uint16_t)(fileBuf[o] | ((uint16_t)fileBuf[o+1] << 8)); };
    auto u64 = [&](size_t o) -> uint64_t { uint64_t v = 0; for (int i = 0; i < 8; i++) v |= ((uint64_t)fileBuf[o+i] << (8*i)); return v; };
    uint64_t phoff = u64(32);
    uint16_t phentsize = u16(54), phnum = u16(56);
    if (slotAddr < loadBase || phoff == 0 || phentsize < 56) return false;
    uint64_t rva = (uint64_t)(slotAddr - loadBase);
    for (uint32_t i = 0; i < phnum; i++) {
        size_t po = (size_t)(phoff + (uint64_t)i * phentsize);
        if (po + 56 > fileBuf.size()) break;
        auto u32at = [&](size_t o) -> uint32_t { return (uint32_t)fileBuf[o] | ((uint32_t)fileBuf[o+1] << 8) | ((uint32_t)fileBuf[o+2] << 16) | ((uint32_t)fileBuf[o+3] << 24); };
        if (u32at(po) != 1) continue; // PT_LOAD
        uint64_t pOffset = u64(po + 8), pVaddr = u64(po + 16), pFilesz = u64(po + 32);
        if (rva >= pVaddr && rva < pVaddr + pFilesz) {
            uint64_t off = pOffset + (rva - pVaddr);
            if (off + 8 > fileBuf.size()) return false;
            slotOffOut = (size_t)off;
            return true;
        }
    }
    return false;
}
static bool _RelSelfIntegrity(const char* selfPath, uintptr_t loadBase)
{
    std::vector<unsigned char> buf;
    if (!_RelReadAll(selfPath, buf)) return true; // fail-open
    size_t slotOff = 0;
    if (!_RelSlotFileOffset(buf, (uintptr_t)(_relIntegBlock + _relIntegSlotOff), loadBase, slotOff)) return true; // fail-open
    uint64_t expected = 0;
    memcpy(&expected, buf.data() + slotOff, 8);
    if (expected == 0) return true; // unpatched dev build: no-op
    memset(buf.data() + slotOff, 0, 8);
    return _RelFnv1a(buf.data(), buf.size()) == expected;
}
// ---- APK v2 signing-block certificate extraction ----
static uint32_t _RelU32(const unsigned char* p) { return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24); }
static uint16_t _RelU16(const unsigned char* p) { return (uint16_t)(p[0] | ((uint16_t)p[1] << 8)); }
static uint64_t _RelU64(const unsigned char* p) { uint64_t v = 0; for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i] << (8*i)); return v; }
struct _RelReader {
    const unsigned char* p; size_t n; size_t off;
    bool u32(uint32_t& v) { if (off + 4 > n) return false; v = _RelU32(p + off); off += 4; return true; }
    bool blob(const unsigned char** d, size_t& len)
    {
        uint32_t l; if (!u32(l)) return false;
        if (off + l > n) return false;
        *d = p + off; len = l; off += l; return true;
    }
    bool done() const { return off >= n; }
};
static bool _RelCertFromSigningBlock(const unsigned char* blk, size_t blkLen, unsigned char digestOut[32])
{
    // blk: whole signing block incl. leading size field and trailing footer.
    if (blkLen < 8 + 24) return false;
    size_t entriesEnd = blkLen - 24;
    size_t pos = 8;
    while (pos + 12 <= entriesEnd) {
        uint64_t len = _RelU64(blk + pos);
        if (len < 4 || pos + 8 + (size_t)len > entriesEnd) return false;
        uint32_t id = _RelU32(blk + pos + 8);
        if (id == 0x7109871a) { // v2 signature
            const unsigned char* v = blk + pos + 12;
            size_t vlen = (size_t)len - 4;
            _RelReader r{v, vlen, 0};
            const unsigned char *signers, *signer = NULL, *signedData = NULL, *certsBuf = NULL, *cert0 = NULL;
            size_t signersLen, signerLen, signedDataLen, certsLen, cert0Len;
            if (!r.blob(&signers, signersLen)) return false;
            _RelReader sr{signers, signersLen, 0};
            if (!sr.blob(&signer, signerLen)) return false;
            _RelReader sdr{signer, signerLen, 0};
            if (!sdr.blob(&signedData, signedDataLen)) return false;
            _RelReader sdd{signedData, signedDataLen, 0};
            const unsigned char* digests; size_t digestsLen;
            if (!sdd.blob(&digests, digestsLen)) return false;
            if (!sdd.blob(&certsBuf, certsLen)) return false;
            _RelReader cr{certsBuf, certsLen, 0};
            if (!cr.blob(&cert0, cert0Len)) return false;
            _RelSha256Of(cert0, cert0Len, digestOut);
            return true;
        }
        pos += 8 + (size_t)len;
    }
    return false;
}
static bool _RelReadRange(FILE* f, uint64_t off, size_t len, std::vector<unsigned char>& out)
{
    if (fseek(f, (long)off, SEEK_SET) != 0) return false;
    out.assign(len, 0);
    return fread(out.data(), 1, len, f) == len;
}
static bool _RelApkCertDigest(const char* apkPath, unsigned char digestOut[32])
{
    FILE* f = fopen(apkPath, "rb");
    if (f == NULL) return false;
    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    if (fsz < 22 + 24) { fclose(f); return false; }
    uint64_t fileSize = (uint64_t)fsz;
    size_t tailLen = (size_t)std::min<uint64_t>(fileSize, 65557 + 22);
    std::vector<unsigned char> tail;
    if (!_RelReadRange(f, fileSize - tailLen, tailLen, tail)) { fclose(f); return false; }
    uint64_t cdOff = 0;
    bool found = false;
    for (size_t i = tailLen - 22 + 1; i-- > 0;) {
        if (_RelU32(tail.data() + i) == 0x06054b50) {
            uint16_t commentLen = _RelU16(tail.data() + i + 20);
            if ((uint64_t)(fileSize - tailLen) + i + 22 + commentLen == fileSize) {
                cdOff = _RelU32(tail.data() + i + 16);
                found = true;
                break;
            }
        }
        if (i == 0) break;
    }
    if (!found || cdOff < 24 || cdOff > fileSize) { fclose(f); return false; }
    unsigned char footer[24];
    if (fseek(f, (long)(cdOff - 24), SEEK_SET) != 0 || fread(footer, 1, 24, f) != 24) { fclose(f); return false; }
    if (memcmp(footer + 8, "APK Sig Block 42", 16) != 0) { fclose(f); return false; }
    uint64_t blockSize = _RelU64(footer);
    if (blockSize < 24 || blockSize + 8 > cdOff || blockSize > (64ull << 20)) { fclose(f); return false; }
    uint64_t blockStart = cdOff - (blockSize + 8);
    std::vector<unsigned char> blk;
    bool okRange = _RelReadRange(f, blockStart, (size_t)(blockSize + 8), blk);
    fclose(f);
    if (!okRange) return false;
    return _RelCertFromSigningBlock(blk.data(), blk.size(), digestOut);
}
static bool _RelSignatureOk(const char* selfPath)
{
    std::string dir = selfPath;
    for (int i = 0; i < 3; i++) { // .../lib/arm64/libmodmenu.so -> app dir
        size_t pos = dir.find_last_of('/');
        if (pos == std::string::npos || pos == 0) return true; // fail-open
        dir = dir.substr(0, pos);
    }
    DIR* d = opendir(dir.c_str());
    if (d == NULL) return true; // fail-open
    bool anyCert = false;
    struct dirent* e;
    while ((e = readdir(d)) != NULL) {
        const char* name = e->d_name;
        size_t nl = strlen(name);
        if (nl < 4 || strcmp(name + nl - 4, ".apk") != 0) continue;
        std::string apkPath = dir + "/" + name;
        unsigned char dig[32];
        if (_RelApkCertDigest(apkPath.c_str(), dig)) {
            anyCert = true;
            if (memcmp(dig, _relCertSha256, 32) == 0) { closedir(d); return true; }
        }
    }
    closedir(d);
    return !anyCert; // fail-open if nothing parsed; fail-closed on mismatch
}
static bool _RelChecksOk()
{
    // [repack76] FAIL-OPEN: protection must never block loading. Offset
    // hiding/encoding (_RelOff/EncOff), the stripped release binary and
    // the silent logs stay, but every runtime check below is advisory
    // only now — the library ALWAYS loads. (repack75 could refuse to
    // init on a legitimate install and leave the game on an endless
    // loading screen.)
    (void)_RelTracerAttached; (void)_RelProcessOk; (void)_RelSelfIntegrity; (void)_RelSignatureOk;
    return true;
}
// ================= end anti-crack =================

static void Il2CppLoad()
{
    if (!_RelChecksOk()) return; // [repack74] anti-crack gate: silent no-init
    LOGI("[+] Initialized 'il2cpp' load...");

    il2cpp_registry_api(libaddress);

    LOGI("[+] Attach il2cpp.");

    Il2CppRuntime* runtime = lib::il2cpp_create_runtime(libaddress);
    if (runtime == NULL)
    {
        LOGE("[!] Fail to attach il2cpp.");
        return;
    }

    LOGI("[+] Il2cpp initialized.");

    // v7 diag: find integrity/nonce flow for sig-check bypass.
#ifndef REL_RELEASE
    // Run on its own thread (with its own thread_attach) so a long scan
    // cannot block Il2CppLoad completion / menu showing.
    {
        Il2CppRuntime* rt = runtime;
        std::thread scanThread([rt]() {
            std::this_thread::sleep_for(std::chrono::seconds(5));
            if (API::il2cpp_thread_attach != NULL && rt != NULL && rt->domain != NULL)
                API::il2cpp_thread_attach(rt->domain);
            DumpIntegrityScan(rt);
            // OctoHook repack15: NO auto metadata dump here. The repack14
            // background memory scan raced scene/heap unmapping and crashed
            // startup before the menu. Metadata dump is manual only
            // (menu -> Log -> "Dump decrypted metadata"), fault-guarded.
        });
        scanThread.detach();
    }
#endif // REL_RELEASE integrity scan thread

    // ---- v8 diagnostics: locate the real integrity flow by name (any ns)
    // and hook the sample-flow candidates with logging. The Unity log shows
    // bracket-obfuscated names, but metadata names here are readable; the
    // hooks tell us which coroutine actually runs the nonce flow.
    auto findClassAnyNs = [&](const char* want) -> Il2CppClass* {
        size_t asmCount = 0;
        const Il2CppAssembly** assemblies = API::il2cpp_domain_get_assemblies(runtime->domain, &asmCount);
        if (assemblies == NULL) return NULL;
        for (size_t a = 0; a < asmCount; a++)
        {
            const Il2CppAssembly* assembly = assemblies[a];
            if (assembly == NULL || assembly->image == NULL) continue;
            const Il2CppImage* image = assembly->image;
            size_t count = (size_t)image->typeCount;
            if (count > 300000) continue;
            for (size_t i = 0; i < count; i++)
            {
                Il2CppClass* klass = (Il2CppClass*)API::il2cpp_image_get_class(image, (uint32_t)i);
                if (klass == NULL || (uintptr_t)klass < 0x10000 || klass->name == NULL) continue;
                if (strcmp(klass->name, want) == 0) return klass;
            }
        }
        return NULL;
    };
    auto dumpMethodsOf = [&](Il2CppClass* klass, const char* tag) {
        if (klass == NULL) { LOGE("[Diag8] %s klass NULL", tag); return; }
        LOGI("[Diag8] DUMP %s class=%s ns=%s", tag, klass->name, klass->namespaze ? klass->namespaze : "");
        void* iter = NULL; const MethodInfo* method;
        while ((method = API::il2cpp_class_get_methods(klass, &iter)) != NULL)
        {
            if (method == NULL || method->name == NULL) continue;
            LOGI("[Diag8] %s METHOD %s rva=0x%lx params=%u tok=%u", tag, method->name,
                 (unsigned long)((uintptr_t)method->methodPointer - runtime->address),
                 (unsigned)method->parameters_count, (unsigned)method->token);
        }
    };
    // method tables for offline MoveNext annotation
    dumpMethodsOf(findClassAnyNs("UnityWebRequest"), "UWR");
    dumpMethodsOf(findClassAnyNs("JsonUtility"), "JSON");
    dumpMethodsOf(findClassAnyNs("JObject"), "JOB");
    dumpMethodsOf(findClassAnyNs("DownloadHandler"), "DLH");

    auto hookByName = [&](const char* cls, const char* meth, int params, void* fake, void** orig, const char* tag) {
        Il2CppClass* klass = findClassAnyNs(cls);
        if (klass == NULL) { LOGE("[Diag8] hook %s: class %s not found", tag, cls); return; }
        const MethodInfo* m = lib::il2cpp_find_method(klass, meth, params);
        if (m == NULL) { LOGE("[Diag8] hook %s: method %s/%d not found", tag, meth, params); return; }
        DobbyHook((void*)m->methodPointer, fake, orig);
        LOGI("[Diag8] hooked %s %s::%s rva=0x%lx", tag, cls, meth, (unsigned long)((uintptr_t)m->methodPointer - runtime->address));
    };
    hookByName("<RequestIntegrityTokenCo>d__15", "MoveNext", 0, (void*)&_DiagMoveNext15, (void**)&g_orig_MoveNext15, "d15");
    hookByName("<RequestIntegrityTokenCoSSB2>d__21", "MoveNext", 0, (void*)&_DiagMoveNext21, (void**)&g_orig_MoveNext21, "d21");
    hookByName("RequestIntegrityTokenAction", "Start", 0, (void*)&_DiagRITAStart, (void**)&g_orig_RITAStart, "start");
    hookByName("RequestIntegrityTokenAction", "RequestIntegrityTokenCoSSB2", 0, (void*)&_DiagCoSSB2, (void**)&g_orig_CoSSB2, "cossb2");
    hookByName("RequestIntegrityTokenAction", "SendTokenToServer2", 1, (void*)&_DiagSend2, (void**)&g_orig_Send2, "send2");
    hookByName("RequestIntegrityTokenAction", "SendTokenToServer", 1, (void*)&_DiagSendSrv, (void**)&g_orig_SendSrv, "sendsrv");
    hookByName("RequestIntegrityTokenAction", "SendIntegrityTokenToServer", 1, (void*)&_DiagSendInteg, (void**)&g_orig_SendInteg, "sendinteg");

    // ---- v8b fix hooks ----
    {
        void* fj = (void*)(libaddress + _RelOff(0xC2B2AE3D25481DF7ULL));
        DobbyHook(fj, (void*)&_DiagFromJsonResp, (void**)&g_orig_FromJsonResp);
        LOGI("[Fix] FromJsonResp hooked rva=0x29CF6B8 orig=%p", g_orig_FromJsonResp);
        hookByName("Debug", "Log", 1, (void*)&_DiagDebugLog, (void**)&g_orig_DebugLog, "dbglog");
        hookByName("Debug", "LogError", 1, (void*)&_DiagDebugLogError, (void**)&g_orig_DebugLogError, "dbgerr");
        // NOTE: hook ONLY ToJson2 (0x459CF0C, the real impl). ToJson1 at
        // 0x459CF04 is an 8-byte stub (mov w1,wzr; b ToJson2) -- hooking both
        // corrupts the stub (v8 bug: infinite _FixToJson1<->_FixToJson2 recursion).
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D238D2443ULL)), (void*)&_FixToJson2, (void**)&g_orig_ToJson2);
        LOGI("[Fix] ToJson2 hooked orig=%p", g_orig_ToJson2);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25488D53ULL)), (void*)&_DiagFromJsonResp2, (void**)&g_orig_FromJsonResp2);
        LOGI("[Fix] FromJsonResp2 hooked orig=%p", g_orig_FromJsonResp2);
        _FixPatchInsn(0x250EA14, 0xD503201F, "send-verdict-check NOP"); // tbz -> fallthrough (success)
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2584334FULL)), (void*)&_DiagReport, (void**)&g_orig_Report);
        LOGI("[Fix] Report250D800 hooked orig=%p", g_orig_Report);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D263A930BULL)), (void*)&_DiagIfaceLog, (void**)&g_orig_IfaceLog);
        LOGI("[Fix] IfaceLog hooked orig=%p", g_orig_IfaceLog);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D263A9267ULL)), (void*)&_DiagIfaceFlush, (void**)&g_orig_IfaceFlush);
        LOGI("[Fix] IfaceFlush hooked orig=%p", g_orig_IfaceFlush);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D239B3C03ULL)), (void*)&_DiagDebugLogDirect, (void**)&g_orig_DebugLogDirect);
        LOGI("[Fix] DebugLogDirect hooked orig=%p", g_orig_DebugLogDirect);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25840C1FULL)), (void*)&_DiagSendMoveNext, (void**)&g_orig_SendMoveNext);
        LOGI("[Fix] SendMoveNext hooked orig=%p", g_orig_SendMoveNext);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2380CF1BULL)), (void*)&_DiagStartCo, (void**)&g_orig_StartCo); // 0x454244C is 8-byte stub (mov x2,xzr; b impl)
        LOGI("[Fix] StartCo hooked orig=%p", g_orig_StartCo);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25843E97ULL)), (void*)&_DiagCreator5D8, (void**)&g_orig_Creator5D8);
        LOGI("[Fix] CreatorD5D8 hooked orig=%p", g_orig_Creator5D8);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25843DC7ULL)), (void*)&_DiagCreator688, (void**)&g_orig_Creator688);
        LOGI("[Fix] CreatorD688 hooked orig=%p", g_orig_Creator688);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25843F5FULL)), (void*)&_DiagM410, (void**)&g_orig_M410);
        LOGI("[Fix] M410 hooked orig=%p", g_orig_M410);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25843FBBULL)), (void*)&_DiagM4F4, (void**)&g_orig_M4F4);
        LOGI("[Fix] M4F4 hooked orig=%p", g_orig_M4F4);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25843C27ULL)), (void*)&_DiagGetD768, (void**)&g_orig_GetD768);
        LOGI("[Fix] GetD768 hooked orig=%p", g_orig_GetD768);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2584379FULL)), (void*)&_DiagGetDCD0, (void**)&g_orig_GetDCD0);
        LOGI("[Fix] GetDCD0 hooked orig=%p", g_orig_GetDCD0);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D258434F3ULL)), (void*)&_DiagReqTokCo, (void**)&g_orig_ReqTokCo);
        LOGI("[Fix] ReqTokCo hooked orig=%p", g_orig_ReqTokCo);
        // ---- OctoHook fix: guest login provider + Photon gates restored ----
        // v8i NOPed the connTail gates (empty AppId 0x20B55F0, IsClientLoggedIn 0x20B5704,
        // AppId Equals 0x20B5E50). Bypassing IsClientLoggedIn made the game connect to Photon
        // WITHOUT a PlayFab session: no Photon auth token, guest "not logged in", zero
        // coins/crystals, multiplayer broken. Those NOPs are removed; the original gates
        // abort and Update retries until the guest login below completes.
        //
        // Account.OnStart (0x2008F1C) picks the login provider:
        //   provider 1 = GooglePlayGames sign-in (fails on a resigned APK: SHA-1 mismatch)
        //   provider 2 = PlayFab LoginWithAndroidDeviceID (guest)  <-- we force this
        // Branches patched: 0x200913C (no stored login type, Android) and
        // 0x20091E4 (stored login type == Google literal): mov w1,#1 -> mov w1,#2.
        _FixPatchInsnChecked(0x200913C, 0x52800021, 0x52800041, "account-login force-android-guest (fresh)");
        _FixPatchInsnChecked(0x20091E4, 0x52800021, 0x52800041, "account-login force-android-guest (stored-google)");
        // Stored login type B branch: mov w1,#3 -> mov w1,#2. Provider 3 is a
        // no-op in the dispatcher (0x2009804/0x200980C), so returning users
        // never logged in at all (repack12 root-cause fix).
        _FixPatchInsnChecked(0x2009208, 0x52800061, 0x52800041, "account-login force-android-guest (stored-type-b)");
        // [repack70] worker early-exit debounce gates -> force main path.
        // Gate A branch at 0x20B5634: tbz w0,#0,main -> unconditional b main.
        // Gate B/C branch at 0x20B56E0: tbnz w0,#0,early -> nop (never early).
        // A stale prefs latch / account flag otherwise makes every worker
        // entry schedule-and-return without ever connecting (region change).
        _FixPatchInsnChecked(0x20B5634, 0x360002E0, 0x14000017, "worker sf0gateA force-main");
        _FixPatchInsnChecked(0x20B56E0, 0x3707FAC0, 0xD503201F, "worker latchgateBC never-early");
        // [repack72] nickname long hack: IsNicknameValid cmp len,#30 -> #100
        _FixPatchInsnChecked(0x1FF2CCC, 0x7100791F, 0x7101911F, "nickname maxlen 30->100");
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D46453ULL)), (void*)&_DiagAcctOnStart, (void**)&g_orig_AcctOnStart);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4D86FULL)), (void*)&_DiagAcctAwake, (void**)&g_orig_AcctAwake);
        LOGI("[OctoHook] Account.Awake hooked orig=%p", g_orig_AcctAwake);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D262A1D33ULL)), (void*)&_DiagSetPlayFabConnect, (void**)&g_orig_SetPlayFabConnect);
        LOGI("[OctoHook] SetPlayFabConnect hooked orig=%p", g_orig_SetPlayFabConnect);
        LOGI("[OctoHook] Account.OnStart hooked orig=%p", g_orig_AcctOnStart);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4796BULL)), (void*)&_DiagAcctLoginProvider, (void**)&g_orig_AcctLoginProvider);
        LOGI("[OctoHook] Account.LoginProvider hooked orig=%p", g_orig_AcctLoginProvider);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D48A0BULL)), (void*)&_DiagAcctLoginAndroid, (void**)&g_orig_AcctLoginAndroid);
        LOGI("[OctoHook] Account.LoginAndroid hooked orig=%p", g_orig_AcctLoginAndroid);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2412EC9BULL)), (void*)&_DiagIsClientLoggedIn, (void**)&g_orig_IsClientLoggedIn);
        // ---- OctoHook repack13: login outcome diagnostics ----
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D241F83DFULL)), (void*)&_DiagSetTitleId, (void**)&g_orig_SetTitleId);
        LOGI("[OctoHook] PlayFabSettings.set_TitleId hooked orig=%p", g_orig_SetTitleId);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D49647ULL)), (void*)&_DiagGoogleLogin, (void**)&g_orig_GoogleLogin);
        LOGI("[OctoHook] GoogleLogin(0x2007D08) hooked orig=%p", g_orig_GoogleLogin);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D49B63ULL)), (void*)&_DiagCombinedInfo, (void**)&g_orig_CombinedInfo);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4AE57ULL)), (void*)&_Diag_LR4518, (void**)&g_orig_LR4518);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4A6A7ULL)), (void*)&_Diag_LR4DE8, (void**)&g_orig_LR4DE8);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4BC3FULL)), (void*)&_Diag_LR5770, (void**)&g_orig_LR5770);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4B4BFULL)), (void*)&_Diag_LR5FF0, (void**)&g_orig_LR5FF0);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4AEEBULL)), (void*)&_Diag_LR45A4, (void**)&g_orig_LR45A4);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D448F7ULL)), (void*)&_Diag_LRA3B8, (void**)&g_orig_LRA3B8);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4B2CBULL)), (void*)&_Diag_PE5984, (void**)&g_orig_PE5984);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4718BULL)), (void*)&_Diag_PE9AC4, (void**)&g_orig_PE9AC4);
        LOGI("[OctoHook] LoginResult/PlayFabError handlers hooked");
        // repack25: post-login stage tracing
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2412AE63ULL)), (void*)&_DiagPlayFabGetCombinedInfo, (void**)&g_orig_PlayFabGetCombinedInfo);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2412A8DBULL)), (void*)&_DiagPlayFabGetPhotonToken, (void**)&g_orig_PlayFabGetPhotonToken);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4815FULL)), (void*)&_DiagPhotonTokenResult, (void**)&g_orig_PhotonTokenResult);
        LOGI("[OctoHook] post-login stage hooks registered (CombinedInfoAPI=%p PhotonTokenAPI=%p PhotonTokenHandler=%p)",
             (void*)g_orig_PlayFabGetCombinedInfo, (void*)g_orig_PlayFabGetPhotonToken, (void*)g_orig_PhotonTokenResult);
#ifndef REL_RELEASE // [repack74] flight-recorder / exception-flight hooks are debug-only
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D239B699FULL)), (void*)&_DiagDebugLogException, (void**)&g_orig_DebugLogException);
        LOGI("[OctoHook] Debug.LogException hooked orig=%p", g_orig_DebugLogException);
        // repack29: flight recorder on LR45A4 post-SetPlayFabConnect callees
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D48C43ULL)), (void*)&_Diag_fr_m670C, (void**)&g_orig_fr_m670C);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D259AA7CFULL)), (void*)&_Diag_fr_m24E4C80, (void**)&g_orig_fr_m24E4C80);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D262A1263ULL)), (void*)&_Diag_fr_OnPlayTutorial, (void**)&g_orig_fr_OnPlayTutorial);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D259AA343ULL)), (void*)&_Diag_fr_m24E480C, (void**)&g_orig_fr_m24E480C);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D48CFBULL)), (void*)&_Diag_fr_m20067B4, (void**)&g_orig_fr_m20067B4);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D263A9C3FULL)), (void*)&_Diag_fr_ReportEvent, (void**)&g_orig_fr_ReportEvent);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D26384383ULL)), (void*)&_Diag_fr_SetString, (void**)&g_orig_fr_SetString);
        LOGI("[OctoHook] flight recorder registered m670C=%p m24E4C80=%p OnPlayTutorial=%p m24E480C=%p m20067B4=%p ReportEvent=%p SetString=%p",
             (void*)g_orig_fr_m670C, (void*)g_orig_fr_m24E4C80, (void*)g_orig_fr_OnPlayTutorial,
             (void*)g_orig_fr_m24E480C, (void*)g_orig_fr_m20067B4, (void*)g_orig_fr_ReportEvent, (void*)g_orig_fr_SetString);
        // repack31: CombinedInfo-handler callees + typed Invoke
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25FB949BULL)), (void*)&_Diag_fr_CheckTasks, (void**)&g_orig_fr_CheckTasks);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D3B9B3ULL)), (void*)&_Diag_fr_LoadInventory, (void**)&g_orig_fr_LoadInventory);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D48547ULL)), (void*)&_Diag_fr_m2006E08, (void**)&g_orig_fr_m2006E08);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C68123ULL)), (void*)&_Diag_fr_m2126A6C, (void**)&g_orig_fr_m2126A6C);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25823D0FULL)), (void*)&_Diag_fr_m256D640, (void**)&g_orig_fr_m256D640);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2380CA17ULL)), (void*)&_Diag_fr_Invoke, (void**)&g_orig_fr_Invoke);
        LOGI("[OctoHook] flight recorder 2 registered CheckTasks=%p LoadInventory=%p m2006E08=%p m2126A6C=%p m256D640=%p Invoke=%p",
             (void*)g_orig_fr_CheckTasks, (void*)g_orig_fr_LoadInventory, (void*)g_orig_fr_m2006E08,
             (void*)g_orig_fr_m2126A6C, (void*)g_orig_fr_m256D640, (void*)g_orig_fr_Invoke);
        // repack32: PhotonToken handler steps
        // repack34: ObscuredToString/PhotonGetVersion hooks removed (hot paths, flooded log in ssb2_log-12).
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2416427BULL)), (void*)&_Diag_fr_SetAuthValues, (void**)&g_orig_fr_SetAuthValues);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25821D0BULL)), (void*)&_Diag_fr_m256F644, (void**)&g_orig_fr_m256F644);
        LOGI("[OctoHook] flight recorder 3 registered SetAuthValues=%p m256F644=%p",
             (void*)g_orig_fr_SetAuthValues, (void*)g_orig_fr_m256F644);
#endif // REL_RELEASE flight recorder hooks
        // ---- OctoHook repack16: button-wiring discovery + account class ----
        // repack18: Button.Press hook (press-time only) instead of
        // UnityEvent.Invoke (fired during menu load -> crash). op_Inequality
        // hook stays removed (hot path).
        {
            auto btnCls = lib::il2cpp_find_class(runtime->domain, "UnityEngine.UI", "Button");
            auto press = (btnCls != NULL) ? lib::il2cpp_find_method(btnCls, "Press", 0) : NULL;
            if (press != NULL)
                DobbyHook((void*)press->methodPointer, (void*)&_DiagButtonPress, (void**)&g_orig_ButtonPress);
            LOGI("[OctoHook] Button.Press hooked press=%p orig=%p", press ? (void*)press : NULL, g_orig_ButtonPress);
            g_InvokableCallClass = lib::il2cpp_find_class(runtime->domain, "UnityEngine.Events", "InvokableCall");
            LOGI("[OctoHook] InvokableCall class=%p", (void*)g_InvokableCallClass);
        }
        // repack17: account class is resolved LAZILY by OctoGetAccountInstance()
        // (menu button, game initialized). No scanning on the loader thread.

        LOGI("[OctoHook] PlayFab IsClientLoggedIn hooked orig=%p", g_orig_IsClientLoggedIn);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25840B1FULL)), (void*)&_DiagGetE050, (void**)&g_orig_GetE050);
        LOGI("[Fix] GetTokenE050 hooked orig=%p", g_orig_GetE050);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D238183FFULL)), (void*)&_DiagLoadSceneStr, (void**)&g_orig_LoadSceneStr);
        LOGI("[Fix] LoadSceneStr hooked orig=%p", g_orig_LoadSceneStr);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D23818143ULL)), (void*)&_DiagLoadSceneInt, (void**)&g_orig_LoadSceneInt);
        LOGI("[Fix] LoadSceneInt hooked orig=%p", g_orig_LoadSceneInt);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2381874BULL)), (void*)&_DiagLoadSceneAsyncStr, (void**)&g_orig_LoadSceneAsyncStr);
        LOGI("[Fix] LoadSceneAsyncStr hooked orig=%p", g_orig_LoadSceneAsyncStr);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D241782F3ULL)), (void*)&_DiagLoadLevelStr, (void**)&g_orig_LoadLevelStr);
        LOGI("[Fix] PhotonLoadLevelStr hooked orig=%p", g_orig_LoadLevelStr);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D24178353ULL)), (void*)&_DiagLoadLevelInt, (void**)&g_orig_LoadLevelInt);
        LOGI("[Fix] PhotonLoadLevelInt hooked orig=%p", g_orig_LoadLevelInt);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DF83BBULL)), (void*)&_DiagConnectToPhoton, (void**)&g_orig_ConnectToPhoton);
        LOGI("[Fix] ConnectToPhoton hooked orig=%p", g_orig_ConnectToPhoton);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D24163E37ULL)), (void*)&_DiagConnectUsingSettings, (void**)&g_orig_ConnectUsingSettings);
        LOGI("[Fix] ConnectUsingSettings hooked orig=%p", g_orig_ConnectUsingSettings);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DFB88FULL)), (void*)&_DiagPhotonWorker, (void**)&g_orig_PhotonWorker);
        LOGI("[Fix] PhotonWorker hooked orig=%p", g_orig_PhotonWorker);
        // [repack70] region-change diagnostics + latch gate hooks
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DFA1F3ULL)), (void*)&_DiagChangeServer70, (void**)&g_orig_ChangeServer70);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25D4654BULL)), (void*)&_DiagHolderGateA70, (void**)&g_orig_HolderGateA70);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2638718BULL)), (void*)&_DiagHolderGateB70, (void**)&g_orig_HolderGateB70);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D26385973ULL)), (void*)&_DiagHolderGateC70, (void**)&g_orig_HolderGateC70);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D263876fbULL)), (void*)&_OPGetInt112, (void**)&g_orig_OPGetInt112); // [repack112] ObscuredPrefs.GetInt @0x1EC9DB4
        DobbyHook((void *)(libaddress + RVA_Camera_set_fieldOfView), (void *)&_CameraSetFov118, (void **)&g_orig_CameraSetFov118); // [repack118] Camera.set_fieldOfView @0x44F9B20
        LOGI("[FOV118] Camera.set_fieldOfView hooked orig=%p", (void *)g_orig_CameraSetFov118);
        LOGI("[InApp112] ObscuredPrefs spoof hooks installed origGetInt=%p", (void*)g_orig_OPGetInt112);
        LOGI("[Fix] repack70 ChangeServer/holder-gate hooks installed origCS=%p origA=%p origB=%p origC=%p",
             (void*)g_orig_ChangeServer70, (void*)g_orig_HolderGateA70, (void*)g_orig_HolderGateB70, (void*)g_orig_HolderGateC70);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D245BF2EFULL)), (void*)&_DiagStrConcat4_42, (void**)&g_orig_StrConcat4_42);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D245BF1E7ULL)), (void*)&_DiagStrConcatArr_42, (void**)&g_orig_StrConcatArr_42);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25EDF733ULL)), (void*)&_DiagStrTransform_42, (void**)&g_orig_StrTransform_42);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D245BF2CFULL)), (void*)&_DiagIsNullOrEmpty_42, (void**)&g_orig_IsNullOrEmpty_42);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D245AA09FULL)), (void*)&_DiagStrOpEq_42, (void**)&g_orig_StrOpEq_42);
        LOGI("[Fix] Worker gate diag hooks installed");
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DF8733ULL)), (void*)&_DiagOnConnMaster42, (void**)&g_orig_OnConnMaster42);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DF9A93ULL)), (void*)&_DiagOnDisconnected42, (void**)&g_orig_OnDisconnected42);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DF898FULL)), (void*)&_DiagOnJoinedLobby42, (void**)&g_orig_OnJoinedLobby42);
        LOGI("[Fix] Photon callback hooks installed origMaster=%p origDisc=%p origLobby=%p", g_orig_OnConnMaster42, g_orig_OnDisconnected42, g_orig_OnJoinedLobby42);
        // repack46: no set_AuthValues DobbyHook (flight-recorder already hooks it; ours failed orig=0 in ssb2_log-24)
        {
            Il2CppDomain* dom42 = (API::il2cpp_domain_get != NULL) ? API::il2cpp_domain_get() : NULL;
            Il2CppClass* pnKls = (dom42 != NULL) ? lib::il2cpp_find_class(dom42, "Photon.Pun", "PhotonNetwork") : NULL;
            const MethodInfo* discM = (pnKls != NULL) ? OctoFindMethodByNameOnly(pnKls, "Disconnect") : NULL;
            LOGI("[Fix] PhotonNetwork.Disconnect resolve kls=%p method=%p mp=%p", (void*)pnKls, (const void*)discM, (discM != NULL) ? (void*)discM->methodPointer : NULL);
            if (discM != NULL && discM->methodPointer != NULL)
                DobbyHook((void*)discM->methodPointer, (void*)&_DiagPhotonDisconnect42, (void**)&g_orig_PhotonDisconnect42);
            // repack56: manual LeaveRoom intent -> Disconnect allowance window
            DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2417FD67ULL)), (void*)&_DiagLeaveRoom42, (void**)&g_orig_LeaveRoom42);
            LOGI("[Fix] LeaveRoom hook installed orig=%p", (void*)g_orig_LeaveRoom42);
        }
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25F6DBCBULL)), (void*)&_DiagUIOnStart, (void**)&g_orig_UIOnStart);
        LOGI("[Fix] UIOnStart hooked orig=%p", g_orig_UIOnStart);
    }


    // DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D265493E3ULL)), (void*)_CanShoot, (void**)&CanShoot);

    // DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2723D563ULL)), (void*)_ObscuredInt_op_Implicit, (void**)&ObscuredInt_op_Implicit);

    // DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D272240A7ULL)), (void*)_HasKey, (void**)&HasKey);

    // DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2655EB07ULL)), (void*)_FireBazooka, (void**)&FireBazooka);

    // TODO(1.9.66): the AirFunctions class could not be identified in the obfuscated dump -- hook disabled.
    // DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D2699403BULL)), (void*)_AirFunctions_OnCollisionEnter, (void**)&AirFunctions_OnCollisionEnter);

    Il2CppClass* bl_MainMenuUI = lib::il2cpp_find_class(runtime->domain, "", "bl_MainMenuUI");
    if (bl_MainMenuUI != NULL)
    {
        auto OnRoomListUpdate = lib::il2cpp_find_method(bl_MainMenuUI, "OnRoomListUpdate", 1);
        if (OnRoomListUpdate != NULL)
            DobbyHook((void*)OnRoomListUpdate->methodPointer, (void*)_bl_MainMenuUI_OnRoomListUpdate, (void**)&bl_MainMenuUI_OnRoomListUpdate);
        // [repack72] lift nickname field character limits at menu start
        auto mmStart72 = lib::il2cpp_find_method(bl_MainMenuUI, "Start", 0);
        if (mmStart72 != NULL && mmStart72->methodPointer != NULL)
            DobbyHook((void*)mmStart72->methodPointer, (void*)_DiagMainMenuStart72, (void**)&g_orig_MMainStart72);
        LOGI("[Fix42] MainMenuUI.Start nick-limit hook installed mp=%p orig=%p",
             mmStart72 ? (void*)mmStart72->methodPointer : NULL, (void*)g_orig_MMainStart72);
    }

    // [repack122] deviceUniqueIdentifier hook (toggle-gated inside the hook;
    // off = original getter, login fallback above guards the spoof string).
    {
        if (libaddress)
            DobbyHook((void *)(libaddress + RVA_PN_CREATEROOM153), (void *)_HookCreateRoom153, (void **)&g_origCreateRoom153);

        auto get_deviceUniqueIdentifier = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "SystemInfo", "get_deviceUniqueIdentifier", 0);
        if (get_deviceUniqueIdentifier != NULL)
            DobbyHook((void*)get_deviceUniqueIdentifier->methodPointer, (void*)_SystemInfo_get_DeviceUniqueIdentifier, (void**)&SystemInfo_get_DeviceUniqueIdentifier);
    }

    auto bl_SitDownObject = lib::il2cpp_find_class(runtime->domain, "", CLS_SITDOWN_OBJECT);
    if (bl_SitDownObject != NULL)
    {
        auto LateUpdate = lib::il2cpp_find_method(bl_SitDownObject, "LateUpdate", 0);
        if (LateUpdate != NULL)
            HOOK(LateUpdate, _bl_SitDownObject_LateUpdate, bl_SitDownObject_LateUpdate);
    }

    auto Transport = lib::il2cpp_find_class(runtime->domain, "", CLS_TRANSPORT_CANDIDATE);
    if (Transport != NULL)
    {
        auto Start = lib::il2cpp_find_method(Transport, "Start", 0);
        if (Start != NULL)
            DobbyHook((void*)Start->methodPointer, (void*)_Transport_Start, (void**)&Transport_Start);
        else // [repack75] obfuscated metadata names: hook by RVA
            DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25F7D7BBULL)), (void*)_Transport_Start, (void**)&Transport_Start);

        auto OnDestroy = lib::il2cpp_find_method(Transport, "OnDestroy", 0);
        if (OnDestroy != NULL)
            DobbyHook((void*)OnDestroy->methodPointer, (void*)_Transport_OnDestroy, (void**)&Transport_OnDestroy);
        else
            DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25F7D297ULL)), (void*)_Transport_OnDestroy, (void**)&Transport_OnDestroy);

        // [repack75] Car God Mode: OnDeath was never hooked, so the vehicle
        // always died. Hook it (name lookup, RVA fallback @0x2232E54).
        auto OnDeath = lib::il2cpp_find_method(Transport, "OnDeath", 0);
        if (OnDeath != NULL)
            DobbyHook((void*)OnDeath->methodPointer, (void*)_Transport_OnDeath, (void**)&Transport_OnDeath);
        else
            DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25F7C51BULL)), (void*)_Transport_OnDeath, (void**)&Transport_OnDeath);
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D258CA15BULL)), (void*)_Transport_RPCTakeDamage, (void**)&Transport_RPCTakeDamage); // [repack111] RPCTakeDamage @0x2584A14
    }

    // DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D26D14A17ULL)), (void*)_OnResponse, (void**)&OnResponse);

    RaiseEventOptions_Default = lib::il2cpp_find_field(lib::il2cpp_find_class(runtime->domain, "Photon.Realtime", "RaiseEventOptions"), "Default");
    SendOptions_SendReliable = lib::il2cpp_find_field(lib::il2cpp_find_class(runtime->domain, "ExitGames.Client.Photon", "SendOptions"), "SendReliable");

    auto Rocket = lib::il2cpp_find_class(runtime->domain, "", CLS_ROCKET);
    if (Rocket != NULL)
    {
        auto Start = lib::il2cpp_find_method(Rocket, "Start", 0);
        if (Start != NULL)
            HOOK(Start, _Rocket_Start, Rocket_Start);

        auto Update = lib::il2cpp_find_method(Rocket, "Update", 0);
        if (Update != NULL)
            HOOK(Update, _Rocket_Update, Rocket_Update);
    }

    /*
    if (il2cpp_dump("/sdcard/Android/data/com.SimpleSandbox2/files/dump.cs"))
        LOGI("[+] Dump done!");
    else
        LOGE("[!] Fail to generate dump.cp");
    */

    auto bl_Shop = lib::il2cpp_find_class(runtime->domain, "", "bl_Shop");
    if (bl_Shop != NULL)
    {
        auto ChangeWeapon = lib::il2cpp_find_method(bl_Shop, "ChangeWeapon", 5);
        if (ChangeWeapon != NULL)
            DobbyHook((void*)ChangeWeapon->methodPointer, (void*)_bl_Shop_ChangeWeapon, (void**)&bl_Shop_ChangeWeapon);

        auto AcceptPlayer = lib::il2cpp_find_method(bl_Shop, "AcceptPlayer", 0);
        if (AcceptPlayer != NULL)
            DobbyHook((void*)AcceptPlayer->methodPointer, (void*)_bl_Shop_AcceptPlayer, (void**)&bl_Shop_AcceptPlayer);

        auto Start = lib::il2cpp_find_method(bl_Shop, "Start", 0);
        if (Start != NULL)
            HOOK(Start, _bl_Shop_Start, bl_Shop_Start);

        auto Update = lib::il2cpp_find_method(bl_Shop, "Update", 0);
        if (Update != NULL)
            HOOK(Update, _bl_Shop_Update, bl_Shop_Update);
    }

    {
        auto bl_AccountInfo = lib::il2cpp_find_class(runtime->domain, "", "bl_AccountInfo");
        if (bl_AccountInfo != NULL)
        {
            bl_AccountInfo_PlayFabPlayerID = lib::il2cpp_find_field(bl_AccountInfo, "PlayFabPlayerID");

            auto OnRegister = lib::il2cpp_find_method(bl_AccountInfo, "OnRegister", 1);
            if (OnRegister != NULL)
                DobbyHook((void*)OnRegister->methodPointer, (void*)_bl_AccountInfo_OnRegister, (void**)&bl_AccountInfo_OnRegister);
        }
    }

    {
        // 1.9.66: bl_TankFunctions / RTC_TankGunController are obfuscated away;
        // hook the tank controller Update instead (see _bl_TankFunctions_LateUpdate).
        auto TankUpdate = lib::il2cpp_find_method(runtime->domain, "", CLS_TANK_CONTROLLER, "Update", 0);
        LOGI("[Fix42] tank Update method: %p", TankUpdate ? (void*)TankUpdate->methodPointer : NULL);
        if (TankUpdate != NULL)
            HOOK(TankUpdate, _bl_TankFunctions_LateUpdate, bl_TankFunctions_LateUpdate);
        else
        {
            LOGI("[Fix42] tank Update find FAILED, RVA fallback 0x2673AC8");
            DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B3D187ULL)), (void*)_bl_TankFunctions_LateUpdate, (void**)&bl_TankFunctions_LateUpdate);
        }
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DF8BDBULL)), (void*)_Class584_Tank_Update, (void**)&Class584_Tank_Update); // [repack111] Class584.Update @0x20B6094
        // tank crypto helpers by RVA (1.9.66): CryptoInt decrypt, CryptoFloat enc/dec
        g_CryptoIntDecrypt = (CryptoIntDecrypt_t)(libaddress + _RelOff(0xC2B2AE3D258D28C7ULL));
        g_CryptoIntEncrypt110 = (_Pair16 (*)(int, void *))(libaddress + _RelOff(0xC2B2AE3D258D2FD3ULL)); // [repack111] CryptoInt encrypt @0x259C49C
        g_CryptoFloatEncrypt = (CryptoFloatEncrypt_t)(libaddress + _RelOff(0xC2B2AE3D25D7FDB7ULL));
        g_CryptoFloatDecrypt = (CryptoFloatDecrypt_t)(libaddress + _RelOff(0xC2B2AE3D25D7F23FULL));
        LOGI("[Fix42] tank helpers set: dec=%p encF=%p decF=%p", (void*)g_CryptoIntDecrypt, (void*)g_CryptoFloatEncrypt, (void*)g_CryptoFloatDecrypt);
    }

    {
        auto get_reloadTime = lib::il2cpp_find_method(runtime->domain, "", "RTC_TankGunController", "]][][][][]]][[]][]][[[[]][[[[][[]]]][]][]]]][]]", 0);
        if (get_reloadTime != NULL)
            DobbyHook((void*)get_reloadTime->methodPointer, (void*)_RTC_TankGunController_get_reloadTime, (void**)&RTC_TankGunController_get_reloadTime);
    }

    // [repack75] direct RVA hooks: base ShootLogic + gun StartReload
    // (see _Tank_ShootLogic / _TankGun_StartReload).
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B3D7A3ULL)), (void*)_Tank_ShootLogic, (void**)&Tank_ShootLogic);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25EE4B37ULL)), (void*)_TankGun_StartReload, (void**)&TankGun_StartReload);

    auto PhotonView = lib::il2cpp_find_class(runtime->domain, "Photon.Pun", "PhotonView");
    if (PhotonView != NULL)
        PhotonView_RPC = (void(*)(uintptr_t, Il2CppString*, Il2CppObject*, Il2CppArray*))(libaddress + RVA_PhotonView_RPC_RpcTarget);

    DobbyHook((void *)(libaddress + RVA_PhotonView_RPC_RpcTarget), (void *)_PhotonView_RPCFCN, (void **)&PhotonView_RPCFCN);

    // repack59: Photon Protect inbound guard (PhotonNetwork.OnEvent + EventData.get_Item)
    EventData_get_Item = (Il2CppObject* (*)(void*, uint8_t, void*))(libaddress + _RelOff(0xC2B2AE3D24696B9FULL));
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D24172ADFULL)), (void*)_PhotonNetwork_OnEvent, (void**)&PhotonNetwork_OnEvent);
    LOGI("[Fix42] PhotonNetwork.OnEvent hook installed (Photon Protect)");

    // repack60: Spawn Hack gate (bl_BuildManager.canspawn, real name in 1.9.66)
    {
        auto canspawn = lib::il2cpp_find_method(runtime->domain, "", "bl_BuildManager", "canspawn", 2);
        LOGI("[Fix42] bl_BuildManager.canspawn: %p", canspawn ? (void*)canspawn->methodPointer : NULL);
        if (canspawn != NULL)
            DobbyHook((void*)canspawn->methodPointer, (void*)_bl_BuildManager_canspawn, (void**)&bl_BuildManager_canspawn);
        else
            DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C88C9BULL)), (void*)_bl_BuildManager_canspawn, (void**)&bl_BuildManager_canspawn);
    }

    // [repack62] Spawn Hack strengthen (StartToNextSpawn), native chat CD
    // (PlayerCanvas sender), Admin Spoof in server-menu cards (builder)
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C89A23ULL)), (void*)_bl_BuildManager_StartToNextSpawn, (void**)&bl_BuildManager_StartToNextSpawn);
    LOGI("[Fix42] repack62 StartToNextSpawn hook orig=%p", (void*)bl_BuildManager_StartToNextSpawn);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C2E0E7ULL)), (void*)_PlayerCanvas_SendChat, (void**)&PlayerCanvas_SendChat);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C15EE3ULL)), (void*)_PlayerCanvas_Update, (void**)&PlayerCanvas_Update); // [repack78] PlayerCanvas.Update @0x215B5AC
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C5A0D7ULL)), (void*)_BaseManager_AntiSpam, (void**)&BaseManager_AntiSpam); // [repack78] anti-spam predicate @0x2114B98
    LOGI("[Fix42] repack62 PlayerCanvas.SendChat hook orig=%p", (void*)PlayerCanvas_SendChat);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25BFFCEFULL)), (void*)_PlayerListBuilder_Update, (void**)&PlayerListBuilder_Update);
    LOGI("[Fix42] repack62 PlayerListBuilder.UpdatePlayerList hook orig=%p", (void*)PlayerListBuilder_Update);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25DC27E7ULL)), (void*)_Movement_CheckGround, (void**)&Movement_CheckGround); // [repack66] InfJump grounded force
    // [repack76] Movement.Update hook removed (see _Movement_CheckGround note).
    LOGI("[Fix42] repack66 Movement.CheckGround hook orig=%p", (void*)Movement_CheckGround);


    auto Application = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Application");
    if (Application != NULL)
    {
        auto Quit0 = lib::il2cpp_find_method(Application, "Quit", 0);
        if (Quit0 != NULL)
            DobbyHook((void *)Quit0->methodPointer, (void *)_Application_Quit, (void **)&Application_Quit);

        auto Quit1 = lib::il2cpp_find_method(Application, "Quit", 1);
        if (Quit1 != NULL)
            DobbyHook((void *)Quit1->methodPointer, (void *)_Application_Quit, (void **)&Application_Quit);
    }

    Il2CppClass* bl_PlayerSetup = lib::il2cpp_find_class(runtime->domain, "", CLS_PLAYER_SETUP);
    if (bl_PlayerSetup != NULL)
    {
        auto Start = (MethodInfo*)lib::il2cpp_find_method(bl_PlayerSetup, "Start", 0);
        if (Start != NULL)
            HOOK(Start, _bl_PlayerSetup_Start, bl_PlayerSetup_Start);

        auto OnDestroy = lib::il2cpp_find_method(bl_PlayerSetup, "OnDestroy", 0);
        if (OnDestroy != NULL)
            HOOK(OnDestroy, _bl_PlayerSetup_OnDestroy, bl_PlayerSetup_OnDestroy);

        auto LateUpdate = lib::il2cpp_find_method(bl_PlayerSetup, "LateUpdate", 0);
        if (LateUpdate != NULL)
            HOOK(LateUpdate, _bl_PlayerSetup_LateUpdate, bl_PlayerSetup_LateUpdate);
    }

    auto PlayerNetwork = lib::il2cpp_find_class(runtime->domain, "", CLS_PLAYER_NETWORK);
    if (PlayerNetwork != NULL)
    {
        auto OnPhotonSerializeView = lib::il2cpp_find_method(PlayerNetwork, "OnPhotonSerializeView", 2);
        if (OnPhotonSerializeView != NULL)
            DobbyHook((void *)OnPhotonSerializeView->methodPointer, (void *)_PlayerNetwork_OnPhotonSerializeView, (void **)&PlayerNetwork_OnPhotonSerializeView);
            if (libaddress)
                DobbyHook((void *)(libaddress + RVA_Class1726_EnterChat), (void *)_Class1726_EnterChat97, (void **)&Class1726_EnterChat97); // [repack97]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerCanvas_EnterMessage), (void *)_PlayerCanvas_EnterMessage98, (void **)&PlayerCanvas_EnterMessage98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int0), (void *)_WeaponItem_Int0_98, (void **)&WeaponItem_Int0_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int1), (void *)_WeaponItem_Int1_98, (void **)&WeaponItem_Int1_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int2), (void *)_WeaponItem_Int2_98, (void **)&WeaponItem_Int2_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int3), (void *)_WeaponItem_Int3_98, (void **)&WeaponItem_Int3_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int4), (void *)_WeaponItem_Int4_98, (void **)&WeaponItem_Int4_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int5), (void *)_WeaponItem_Int5_98, (void **)&WeaponItem_Int5_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int6), (void *)_WeaponItem_Int6_98, (void **)&WeaponItem_Int6_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_WeaponItem_Int7), (void *)_WeaponItem_Int7_98, (void **)&WeaponItem_Int7_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_ShopItemBase_Bool0), (void *)_ShopItemBase_Bool0_98, (void **)&ShopItemBase_Bool0_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_ShopItemBase_Bool1), (void *)_ShopItemBase_Bool1_98, (void **)&ShopItemBase_Bool1_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_ShopItemBase_Bool2), (void *)_ShopItemBase_Bool2_98, (void **)&ShopItemBase_Bool2_98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_BlShop_OpenPanel), (void *)_BlShop_OpenPanel98, (void **)&BlShop_OpenPanel98); // [repack98]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerTraining_OnStart), (void *)_PlayerTraining_OnStart102, (void **)&PlayerTraining_OnStart102); // [repack102] auto tutorial skip
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerCanvas_Awake), (void *)_PlayerCanvas_Awake103, (void **)&PlayerCanvas_Awake103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerCanvas_Start2), (void *)_PlayerCanvas_Start103, (void **)&PlayerCanvas_Start103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerCanvas_MsgCharsOk), (void *)_PlayerCanvas_MsgCharsOk103, (void **)&PlayerCanvas_MsgCharsOk103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerCanvas_Sanitize), (void *)_PlayerCanvas_Sanitize103, (void **)&PlayerCanvas_Sanitize103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PlayerCanvas_DisplayName), (void *)_PlayerCanvas_DisplayName103, (void **)&PlayerCanvas_DisplayName103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_BaseManager_SetRestriction), (void *)_BaseManager_SetRestriction103, (void **)&BaseManager_SetRestriction103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_BuildManager_CanSpawn), (void *)_BuildManager_CanSpawn103, (void **)&BuildManager_CanSpawn103); // [repack103]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_Class918_Start), (void *)_Class918_Start104, (void **)&Class918_Start104); // [repack104]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_Class918_RefreshName), (void *)_Class918_Refresh104, (void **)&Class918_Refresh104); // [repack104]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet0), (void *)_CanGet0_105, (void **)&CanGetOrig0_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet1), (void *)_CanGet1_105, (void **)&CanGetOrig1_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet2), (void *)_CanGet2_105, (void **)&CanGetOrig2_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet3), (void *)_CanGet3_105, (void **)&CanGetOrig3_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet4), (void *)_CanGet4_105, (void **)&CanGetOrig4_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet5), (void *)_CanGet5_105, (void **)&CanGetOrig5_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet6), (void *)_CanGet6_105, (void **)&CanGetOrig6_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet7), (void *)_CanGet7_105, (void **)&CanGetOrig7_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_CanGet8), (void *)_CanGet8_105, (void **)&CanGetOrig8_105); // [repack105]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_Photon_DestroyGO), (void *)_PhotonDestroyGO107, (void **)&PhotonDestroyGO107Orig); // [repack107]
            if (libaddress) DobbyHook((void *)(libaddress + RVA_PN_SetPet), (void *)_PNSetPet107, (void **)&PNSetPet107Orig); // [repack107]
            if (libaddress)
            {
                DobbyHook((void *)(libaddress + RVA_Physics_Raycast_HitRef), (void *)_Physics_Raycast_HitRef94, (void **)&Physics_Raycast_HitRef94); // [repack94]
                DobbyHook((void *)(libaddress + RVA_SpringJoint_set_spring), (void *)_SpringJoint_set_spring94, (void **)&SpringJoint_set_spring94); // [repack94]
            }
    }

    GetPlayerCombinedInfoRequestParams_class = lib::il2cpp_find_class(runtime->domain, "PlayFab.ClientModels", "GetPlayerCombinedInfoRequestParams");
    LoginWithCustomIDRequest_class = lib::il2cpp_find_class(runtime->domain, "PlayFab.ClientModels", "LoginWithCustomIDRequest");

    auto PlayerCharacterController_LateUpdate_ptr = lib::il2cpp_find_method(runtime->domain, "", CLS_PLAYER_CHARACTER_CONTROLLER, "LateUpdate", 0);
    if (PlayerCharacterController_LateUpdate_ptr != NULL)
        HOOK(PlayerCharacterController_LateUpdate_ptr, _PlayerCharacterController_LateUpdate, PlayerCharacterController_LateUpdate);

    Room_SetCustomProperties = lib::il2cpp_find_method(runtime->domain, "Photon.Realtime", "Room", "SetCustomProperties", 3);

    // Hashtable
    Hashtable = lib::il2cpp_find_class(runtime->domain, "ExitGames.Client.Photon", "Hashtable");
    if (Hashtable != NULL)
    {
        Hashtable_set_Item = lib::il2cpp_find_method(Hashtable, "set_Item", 2);
        Hashtable_get_Item = lib::il2cpp_find_method(Hashtable, "get_Item", 1);
        Hashtable_ToString = lib::il2cpp_find_method(Hashtable, "ToString", 0);
    }

    // Player
    Player_SetCustomProperties = lib::il2cpp_find_method(runtime->domain, "Photon.Realtime", "Player", "SetCustomProperties", 3);

    auto PlayerShooter_Update_fcn = lib::il2cpp_find_method(runtime->domain, "", CLS_PLAYER_SHOOTER, "Update", 0);
    if (PlayerShooter_Update_fcn)
        HOOK(PlayerShooter_Update_fcn, _PlayerShooter_Update, PlayerShooter_Update);

    // repack52: God Mode hooks (byte RPC, int flamethrower-tick RPCs, internal floats, Awake cache)
    DobbyHook((void*)(libaddress + RVA_AimKill_TakeDamage), (void*)_PlayerHealth_TakeDamageGod, (void**)&g_orig_TakeDamageGod);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B1E36BULL)), (void*)_PlayerHealth_TakeDamageIntGodA, (void**)&g_orig_TakeDamageIntGodA);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B1E783ULL)), (void*)_PlayerHealth_TakeDamageIntGodB, (void**)&g_orig_TakeDamageIntGodB);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B0059FULL)), (void*)_PlayerHealth_TakeDamageFloatGod1, (void**)&g_orig_TakeDamageFloatGod1);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B01BA7ULL)), (void*)_PlayerHealth_TakeDamageFloatGod2, (void**)&g_orig_TakeDamageFloatGod2);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B01A93ULL)), (void*)_PlayerHealth_TakeDamageFloatGod3, (void**)&g_orig_TakeDamageFloatGod3);
    DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25B0079BULL)), (void*)_PlayerHealth_AwakeGod, (void**)&g_orig_PlayerHealthAwakeGod);
    LOGI("[Fix] GodMode hooks installed byte=%p intA=%p intB=%p awake=%p", (void*)g_orig_TakeDamageGod, (void*)g_orig_TakeDamageIntGodA, (void*)g_orig_TakeDamageIntGodB, (void*)g_orig_PlayerHealthAwakeGod);

    auto BaseManager = lib::il2cpp_find_class(runtime->domain, "", CLS_BASE_MANAGER);
    g_BaseManagerKlass = BaseManager;
    g_mOnPlayerProps = (BaseManager != NULL) ? lib::il2cpp_find_method(BaseManager, "OnPlayerPropertiesUpdate", 2) : NULL;
    LOGI("[Fix42] repack62 BaseManager=%p OnPlayerPropertiesUpdate=%p", (void*)BaseManager, (void*)g_mOnPlayerProps);
    if (BaseManager != NULL)
    {
        BaseManager_OnSpawnPlayer = lib::il2cpp_find_method(BaseManager, "OnSpawnPlayer", 0);

        auto Start = lib::il2cpp_find_method(BaseManager, "Start", 0);
        if (Start != NULL)
            HOOK(Start, _BaseManager_Start, BaseManager_Start);

        // repack53: direct RVA hook (name/count lookup was failing)
        DobbyHook((void*)(libaddress + _RelOff(0xC2B2AE3D25C5C483ULL)), (void*)_BaseManager_MovementLogicRPC, (void**)&BaseManager_MovementLogicRPC);
        LOGI("[Fix] AntiKick MovementLogicRPC hook installed orig=%p", (void*)BaseManager_MovementLogicRPC);

        // repack55: firerate-complete hooks (direct RVA, PlayerShooter methods)
        DobbyHook((void*)(libaddress + RVA_Shooter_DelayAction), (void*)_PlayerShooter_DelayAction, (void**)&PlayerShooter_DelayAction);
        LOGI("[Fix] Firerate DelayAction hook installed orig=%p", (void*)PlayerShooter_DelayAction);
        DobbyHook((void*)(libaddress + RVA_Shooter_RpcRateLimit), (void*)_PlayerShooter_RpcRateLimit, (void**)&PlayerShooter_RpcRateLimit);
        LOGI("[Fix] Firerate RpcRateLimit hook installed orig=%p", (void*)PlayerShooter_RpcRateLimit);

        /*
        auto MessageMain_fcn = lib::il2cpp_find_method(BaseManager, "MessageMain", 2);
        if (MessageMain_fcn)
            HOOK(MessageMain_fcn, _BaseManager_MessageMain, BaseManager_MessageMain);
        */

        // auto OnPlayerPropertiesUpdate = lib::il2cpp_find_method(BaseManager, "OnPlayerPropertiesUpdate", 2);
        // if (OnPlayerPropertiesUpdate)
            // DobbyHook((void *)OnPlayerPropertiesUpdate->methodPointer, (void *)_BaseManager_OnPlayerPropertiesUpdate, (void **)&BaseManager_OnPlayerPropertiesUpdate);
            // HOOK(OnPlayerPropertiesUpdate_fcn, _BaseManager_OnPlayerPropertiesUpdate, BaseManager_OnPlayerPropertiesUpdate);
    }

    auto PlayerPrefs = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "PlayerPrefs");
    if (PlayerPrefs)
    {
        PlayerPrefs_SetString = lib::il2cpp_find_method(PlayerPrefs, "SetString", 2);

        PlayerPrefs_GetString = lib::il2cpp_find_method(PlayerPrefs, "GetString", 2);

        auto HasKey = lib::il2cpp_find_method(PlayerPrefs, "HasKey", 1);
        if (HasKey != NULL)
            DobbyHook((void *)HasKey->methodPointer, (void *)_PlayerPrefs_HasKey, (void **)&PlayerPrefs_HasKey);
    }

    auto CryptoInt3 = lib::il2cpp_find_method(runtime->domain, "", "CryptoInt3", ".ctor", 1);
    if (CryptoInt3 != NULL)
        CryptoInt3_CryptoInt3 = (void(*)(uintptr_t, int))CryptoInt3->methodPointer;

    auto CryptoInt = lib::il2cpp_find_method(runtime->domain, "", CLS_CRYPTO_INT_STRUCT, ".ctor", 1);
    if (CryptoInt != NULL)
        CryptoInt_CryptoInt = (void(*)(uintptr_t, int))CryptoInt->methodPointer;

    auto CryptoBool = lib::il2cpp_find_method(runtime->domain, "", CLS_CRYPTO_BOOL, ".ctor", 1);
    if (CryptoBool != NULL)
        CryptoBool_CryptoBool = (void(*)(uintptr_t, bool))CryptoBool->methodPointer;
    LOGI("[Unlock109] CryptoBool by-name resolve=%p (null -> RVA fallback used)", (void *)CryptoBool_CryptoBool);

    auto CryptoFloat = lib::il2cpp_find_method(runtime->domain, "", "CryptoFloat", ".ctor", 1);
    if (CryptoFloat != NULL)
        CryptoFloat_CryptoFloat = (void(*)(uintptr_t, float))CryptoFloat->methodPointer;

    ObscuredShort_class = lib::il2cpp_find_class(runtime->domain, "CodeStage.AntiCheat.ObscuredTypes", "ObscuredShort");


    auto ObscuredString = lib::il2cpp_find_method(runtime->domain, "CodeStage.AntiCheat.ObscuredTypes", "ObscuredString", ".ctor", 1);
    if (ObscuredString != NULL)
        ObscuredString_ObscuredString = (void(*)(uintptr_t, Il2CppString*))ObscuredString->methodPointer;

    auto ObscuredFloat = lib::il2cpp_find_method(runtime->domain, "CodeStage.AntiCheat.ObscuredTypes", "ObscuredFloat", ".ctor", 1);
    if (ObscuredFloat != NULL)
        ObscuredFloat_ObscuredFloat = (void(*)(uintptr_t, float))ObscuredFloat->methodPointer;

    auto ObscuredInt = lib::il2cpp_find_method(runtime->domain, "CodeStage.AntiCheat.ObscuredTypes", "ObscuredInt", ".ctor", 1);
    if (ObscuredInt != NULL)
        ObscuredInt_ObscuredInt = (void(*)(uintptr_t, int))ObscuredInt->methodPointer; // [repack73] was ObscuredFloat->methodPointer (typo)

    auto ObscuredBool = lib::il2cpp_find_method(runtime->domain, "CodeStage.AntiCheat.ObscuredTypes", "ObscuredBool", ".ctor", 1);
    if (ObscuredBool != NULL)
        ObscuredBool_ObscuredBool = (void(*)(uintptr_t, bool))ObscuredBool->methodPointer;

    auto PlayFabClientAPI = lib::il2cpp_find_class(runtime->domain, "PlayFab", "PlayFabClientAPI");
    if (PlayFabClientAPI != NULL)
    {
        auto LoginWithAndroidDeviceID = lib::il2cpp_find_method(PlayFabClientAPI, "LoginWithAndroidDeviceID", 5);
        if (LoginWithAndroidDeviceID)
            DobbyHook((void *)LoginWithAndroidDeviceID->methodPointer, (void *)_PlayFabClientAPI_LoginWithAndroidDeviceID, (void **)&PlayFabClientAPI_LoginWithAndroidDeviceID);

        // repack13 diag: cache PlayFabSettings.get_TitleId MethodInfo.
        auto PlayFabSettingsCls = lib::il2cpp_find_class(runtime->domain, "PlayFab", "PlayFabSettings");
        if (PlayFabSettingsCls != NULL)
        {
            auto getTitleId = lib::il2cpp_find_method(PlayFabSettingsCls, "get_TitleId", 0);
            if (getTitleId != NULL)
                g_miGetTitleId = (void*)getTitleId;
        }
        LOGI("[OctoHook] get_TitleId MethodInfo=%p", g_miGetTitleId);

        // repack15: old-source CustomID admin login entry points.
        auto LoginWithCustomID = lib::il2cpp_find_method(PlayFabClientAPI, "LoginWithCustomID", 5);
        if (LoginWithCustomID != NULL)
        {
            g_LoginWithCustomIDFn = (void*)LoginWithCustomID->methodPointer;
            g_miLoginWithCustomID = (void*)LoginWithCustomID;
        }
        auto custCls = lib::il2cpp_find_class(runtime->domain, "PlayFab.ClientModels", "LoginWithCustomIDRequest");
        if (custCls != NULL)
        {
            if (LoginWithCustomIDRequest_class == NULL)
                LoginWithCustomIDRequest_class = custCls;
            auto custCtor = lib::il2cpp_find_method(custCls, ".ctor", 0);
            if (custCtor != NULL)
            {
                g_LoginCustomCtorFn = (void*)custCtor->methodPointer;
                g_miLoginCustomCtor = (void*)custCtor;
            }
        }
        LOGI("[OctoHook] LoginWithCustomID fn=%p mi=%p ctor=%p class=%p", g_LoginWithCustomIDFn, g_miLoginWithCustomID, g_LoginCustomCtorFn, (void*)LoginWithCustomIDRequest_class);
    }

    auto Transform = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Transform");
    if (Transform != NULL)
    {
        Transform_get_position = lib::il2cpp_find_method(Transform, "get_position", 0);
        Transform_set_position = lib::il2cpp_find_method(Transform, "set_position", 1);
        Transform_set_rotation = lib::il2cpp_find_method(Transform, "set_rotation", 1);
    }

    // Class
    Vector3_class = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Vector3");
    String_class = lib::il2cpp_find_class(runtime->domain, "System", "String");
    Single_class = lib::il2cpp_find_class(runtime->domain, "System", "Single");
    Object_class = lib::il2cpp_find_class(runtime->domain, "System", "Object");
    Int32 = lib::il2cpp_find_class(runtime->domain, "System", "Int32");
    Int16 = lib::il2cpp_find_class(runtime->domain, "System", "Int16");
    Byte110 = lib::il2cpp_find_class(runtime->domain, "System", "Byte");
    LOGI("[Id110] Byte class resolve=%p", (void *)Byte110);
    Byte = lib::il2cpp_find_class(runtime->domain, "System", "Byte");
    auto IntPtr = lib::il2cpp_find_class(runtime->domain, "System", "IntPtr");

    // bl_PlayerCanvas
    bl_PlayerCanvas_get_Instance = lib::il2cpp_find_method(runtime->domain, "", CLS_PLAYER_CANVAS, "get_Instance", 0);
    bl_PlayerCanvas_OnChangeWeapon = lib::il2cpp_find_method(runtime->domain, "", CLS_PLAYER_CANVAS, "OnChangeWeapon", 1);

    // Type
    Type_GetType = lib::il2cpp_find_method(runtime->domain, "System", "Type", "GetType", 1);

    // Resources
    Resources_FindObjectsOfTypeAll = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Resources", "FindObjectsOfTypeAll", 1);
    Resources_Load = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Resources", "Load", 1);

    // Object
    Object_FindObjectsOfType = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Object", "FindObjectsOfType", 1);
    Object_Instantiate = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Object", "Instantiate", 1);
    Object_DestroyImmediate = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Object", "DestroyImmediate", 1);
    Object_Destroy = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Object", "Destroy", 1);

    Component_get_gameObject = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Component", "get_gameObject", 0);
    Component_get_transform = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Component", "get_transform", 0);
    Component_GetComponent = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Component", "GetComponent", 1);

    // [repack62] UI reflection for in-game Admin Spoof cards
    {
        auto TextKlass62 = lib::il2cpp_find_class(runtime->domain, "UnityEngine.UI", "Text");
        if (TextKlass62 != NULL)
        {
            g_mGetText = lib::il2cpp_find_method(TextKlass62, "get_text", 0);
            g_mSetText = lib::il2cpp_find_method(TextKlass62, "set_text", 1);
        }
        auto TransformKlass62 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Transform");
        if (TransformKlass62 != NULL)
        {
            g_mGetChild = lib::il2cpp_find_method(TransformKlass62, "GetChild", 1);
            g_mGetChildCount = lib::il2cpp_find_method(TransformKlass62, "get_childCount", 0);
        }
        auto GameObjectKlass62 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "GameObject");
        if (GameObjectKlass62 != NULL)
            g_mGetCompsInChildren = lib::il2cpp_find_method(GameObjectKlass62, "GetComponentsInChildren", 1);
        auto RigidbodyKlass64 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Rigidbody"); // [repack64] teleport velocity kill
        if (RigidbodyKlass64 != NULL)
            g_mRbSetVelocity = lib::il2cpp_find_method(RigidbodyKlass64, "set_velocity", 1);
        g_mRbGetVelocity = (RigidbodyKlass64 != NULL) ? lib::il2cpp_find_method(RigidbodyKlass64, "get_velocity", 0) : NULL; // [repack65]
        // [repack65] spinbot rotation + custom sky color
        g_mTpGetRot = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "get_rotation", 0);
        // [repack79] head-chams resolves
        g_mTpSetParent79 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "SetParent", 2);
        g_mTpSetLocalScale79 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "set_localScale", 1);
        g_mTpSetLocalPos79 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "set_localPosition", 1);
        {
            auto RendererKlass79 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Renderer");
            if (RendererKlass79 != NULL)
                g_mRendGetMat79 = lib::il2cpp_find_method(RendererKlass79, "get_material", 0);
            auto MaterialKlass79 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Material");
            if (MaterialKlass79 != NULL)
                g_mMatSetShader79 = lib::il2cpp_find_method(MaterialKlass79, "set_shader", 1);
        }
        {
            auto RenderSettingsKlass65 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "RenderSettings");
            if (RenderSettingsKlass65 != NULL)
            {
                g_mRSGetSkybox = lib::il2cpp_find_method(RenderSettingsKlass65, "get_skybox", 0);
                g_mRSSetFogColor = lib::il2cpp_find_method(RenderSettingsKlass65, "set_fogColor", 1);
                g_mRSSetAmbientLight = lib::il2cpp_find_method(RenderSettingsKlass65, "set_ambientLight", 1);
            }
            auto MaterialKlass65 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Material");
            if (MaterialKlass65 != NULL)
            {
                g_mMatSetColor = lib::il2cpp_find_method(MaterialKlass65, "SetColor", 2);
                g_mMatCtor = lib::il2cpp_find_method(MaterialKlass65, ".ctor", 1);          // [repack66]
                g_mMatHasProperty = lib::il2cpp_find_method(MaterialKlass65, "HasProperty", 1); // [repack66]
                g_MaterialKlass65 = MaterialKlass65;                                        // [repack66]
            }
            if (RenderSettingsKlass65 != NULL)
                g_mRSSetSkybox = lib::il2cpp_find_method(RenderSettingsKlass65, "set_skybox", 1); // [repack66]
            auto ShaderKlass66 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Shader");
            if (ShaderKlass66 != NULL)
                g_mShaderFind = lib::il2cpp_find_method(ShaderKlass66, "Find", 1); // [repack66]
        }
        LOGI("[Fix42] repack65 resolves: getRot=%p getVel=%p skybox=%p fog=%p amb=%p setColor=%p",
             (void*)g_mTpGetRot, (void*)g_mRbGetVelocity, (void*)g_mRSGetSkybox, (void*)g_mRSSetFogColor, (void*)g_mRSSetAmbientLight, (void*)g_mMatSetColor);
        // [repack67] skin sync bypass (direct OpSet) + photon destroy
        g_PhotonNetworkKlass67 = lib::il2cpp_find_class(runtime->domain, "Photon.Pun", "PhotonNetwork");
        g_mOpSetPropsOfActor = lib::il2cpp_find_method(runtime->domain, "Photon.Realtime", "LoadBalancingClient", "OpSetCustomPropertiesOfActor", 4);
        g_mPhDestroy = lib::il2cpp_find_method(runtime->domain, "Photon.Pun", "PhotonNetwork", "Destroy", 1);
        LOGI("[Fix42] repack67 resolves: PhotonNetwork=%p OpSetPropsOfActor=%p PhDestroy=%p",
             (void*)g_PhotonNetworkKlass67, (void*)g_mOpSetPropsOfActor, (void*)g_mPhDestroy);
        LOGI("[Fix42] repack62 UI methods: get_text=%p set_text=%p GetChild=%p childCount=%p GetCompsInChildren=%p",
             (void*)g_mGetText, (void*)g_mSetText, (void*)g_mGetChild, (void*)g_mGetChildCount, (void*)g_mGetCompsInChildren);
    }

    // GameObject
    auto GameObject_CreatePrimitive = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "GameObject", "CreatePrimitive", 1);
    g_mCreatePrimitive79 = GameObject_CreatePrimitive; // [repack79] head chams
    auto GameObject_AddComponent = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "GameObject", "AddComponent", 1);
    GameObject_GetComponent = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "GameObject", "GetComponent", 1);

    // [cam164] tung tung sahur mesh swap
    g_MeshKlass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Mesh");
    g_MeshFilterKlass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "MeshFilter");
    g_MeshRendererKlass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "MeshRenderer");
    g_TexKlass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Texture2D");
    g_Color32Klass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Color32");
    g_Vector2Klass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Vector2");
    if (g_MeshKlass164) {
        g_mMeshCtor164 = lib::il2cpp_find_method(g_MeshKlass164, ".ctor", 0);
        g_mMeshSetVerts164 = lib::il2cpp_find_method(g_MeshKlass164, "set_vertices", 1);
        g_mMeshSetUv164 = lib::il2cpp_find_method(g_MeshKlass164, "set_uv", 1);
        g_mMeshSetTris164 = lib::il2cpp_find_method(g_MeshKlass164, "set_triangles", 1);
        g_mMeshRenorm164 = lib::il2cpp_find_method(g_MeshKlass164, "RecalculateNormals", 0);
    }
    if (g_MeshFilterKlass164)
        g_mMFSetShared164 = lib::il2cpp_find_method(g_MeshFilterKlass164, "set_sharedMesh", 1);
    g_Vector3Klass = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Vector3");
    g_Int32Klass = lib::il2cpp_find_class(runtime->domain, "System", "Int32");
    g_ComponentKlass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Component");
    g_mGoAddComp79 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "GameObject", "AddComponent", 1);
    g_TexSetWrap164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Texture", "set_wrapMode", 1);
    g_TexSetFilter164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Texture", "set_filterMode", 1);
    g_TransformKlass164 = lib::il2cpp_find_class(runtime->domain, "UnityEngine", "Transform");
    if (g_TexKlass164) {
        g_mTexCtor164 = lib::il2cpp_find_method(g_TexKlass164, ".ctor", 2);
        g_mTexSetPix164 = lib::il2cpp_find_method(g_TexKlass164, "SetPixels32", 1);
        g_mTexApply164 = lib::il2cpp_find_method(g_TexKlass164, "Apply", 0);
    }
    if (g_MeshRendererKlass164) {
        g_mRendSetEn164 = lib::il2cpp_find_method(g_MeshRendererKlass164, "set_enabled", 1);
        g_mRendSetMat164 = lib::il2cpp_find_method(g_MeshRendererKlass164, "set_material", 1);
    }
    if (g_MaterialKlass65) {
        g_mMatSetMainTex164 = lib::il2cpp_find_method(g_MaterialKlass65, "set_mainTexture", 1);
        g_mMatCreate164 = lib::il2cpp_find_method(g_MaterialKlass65, "Create", 1);
    }
    g_mCompSetEn164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Component", "set_enabled", 1);
    g_mGoGetCompsInCh164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "GameObject", "GetComponentsInChildren", 1);
    if (g_Vector2Klass164)
        g_mTfSetEuler164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "set_localEulerAngles", 1);
    g_mTfSetParent164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "SetParent", 1);
    g_mTfSetScale164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "Transform", "set_localScale", 1);
    g_mGoGetCompStr164 = lib::il2cpp_find_method(runtime->domain, "UnityEngine", "GameObject", "GetComponent", 1);

    // SceneManager
    SceneManager_GetActiveScene = lib::il2cpp_find_method(runtime->domain, "UnityEngine.SceneManagement", "SceneManager", "GetActiveScene", 0);
    SceneManager_LoadScene = lib::il2cpp_find_method(runtime->domain, "UnityEngine.SceneManagement", "SceneManager", "LoadScene", 1);
    auto SceneManager_add_sceneLoaded = lib::il2cpp_find_method(runtime->domain, "UnityEngine.SceneManagement", "SceneManager", "add_sceneLoaded", 1);

    auto CallAnticCheatCheck_Method = lib::il2cpp_find_method(runtime->domain, "", "IIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIII", "IIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIII", 0);
    if (CallAnticCheatCheck_Method != NULL)
        DobbyHook((void *)(CallAnticCheatCheck_Method->methodPointer), (void *)_CallAnticCheatCheck, (void **)&CallAnticCheatCheck);
    else
        LOGE("[!] Anti-cheat hook target not found (name changed in 1.9.66?)");

    auto RequestIntegrityToken_Start_Method = lib::il2cpp_find_method(runtime->domain, "", "RequestIntegrityToken", "Start", 0);
    if (RequestIntegrityToken_Start_Method != NULL)
    {
        // DobbyHook((void *)(RequestIntegrityToken_Start_Method->methodPointer), (void *)_CallAnticCheatCheck, (void **)&CallAnticCheatCheck);
        // DobbyHook((void *)RequestIntegrityToken_Start_Method->methodPointer, (void *)_RequestIntegrityToken_Start, (void **)&RequestIntegrityToken_Start);
    }

    // PhotonNetwork
    PhotonNetwork_get_CurrentRoom = lib::il2cpp_find_method(runtime->domain, "Photon.Pun", "PhotonNetwork", "get_CurrentRoom", 0);
    PhotonNetwork_get_LocalPlayer = lib::il2cpp_find_method(runtime->domain, "Photon.Pun", "PhotonNetwork", "get_LocalPlayer", 0);
    PhotonNetwork_get_PlayerList = lib::il2cpp_find_method(runtime->domain, "Photon.Pun", "PhotonNetwork", "get_PlayerList", 0);
    PhotonNetwork_Instantiate = lib::il2cpp_find_method(runtime->domain, "Photon.Pun", "PhotonNetwork", "Instantiate", 5);

    auto PhotonNetwork = lib::il2cpp_find_class(runtime->domain, "Photon.Pun", "PhotonNetwork");
    if (PhotonNetwork != NULL)
    {

        PhotonNetwork_get_AppVersion = lib::il2cpp_find_method(PhotonNetwork, "get_AppVersion", 0);

        PhotonNetwork_get_InRoom = lib::il2cpp_find_method(PhotonNetwork, "get_InRoom", 0);

        PhotonNetwork_RaiseEventInternal = lib::il2cpp_find_method(PhotonNetwork, "RaiseEventInternal", 4);        {   // [cam134] pose injection directly into the outgoing packet
            auto PosCtrl134 = lib::il2cpp_find_class(runtime->domain, "Photon.Pun", "PhotonTransformViewPositionControl");
            auto RotCtrl134 = lib::il2cpp_find_class(runtime->domain, "Photon.Pun", "PhotonTransformViewRotationControl");
            if (PosCtrl134)
            {
                auto m = lib::il2cpp_find_method(PosCtrl134, "OnPhotonSerializeView", 3);
                if (m) DobbyHook((void *)m->methodPointer, (void *)_PTVPos_OnSerialize134, (void **)&PTVPos_OnSerialize_orig134);
            }
            if (RotCtrl134)
            {
                auto m = lib::il2cpp_find_method(RotCtrl134, "OnPhotonSerializeView", 3);
                if (m) DobbyHook((void *)m->methodPointer, (void *)_PTVRot_OnSerialize134, (void **)&PTVRot_OnSerialize_orig134);
            }
        }
        auto DeserializeView132 = lib::il2cpp_find_method(PhotonView, "DeserializeView", 2); // [cam132]
        if (DeserializeView132 != NULL)
            DobbyHook((void *)DeserializeView132->methodPointer, (void *)_PhotonView_DeserializeView132, (void **)&PhotonView_DeserializeView_orig132);
        PhotonNetwork_RaiseEventInternal = lib::il2cpp_find_method(PhotonNetwork, "RaiseEventInternal", 4);
        g_sendOpts131 = lib::il2cpp_find_class(runtime->domain, "ExitGames.Client.Photon", "SendOptions"); // [cam131]
        if (libaddress)
            DobbyHook((void *)(libaddress + RVA_SpawnObject138), (void *)_bl_SpawnObject138, (void **)&bl_SpawnObject138); // [cam138] props-per-spawn
        if (libaddress) // [cam151] capture bl_CreateGame so we can drive its own CreateRoom()
        {
            Il2CppDomain *dom151 = API::il2cpp_domain_get ? (Il2CppDomain *)API::il2cpp_domain_get() : NULL;
            Il2CppClass *cgKls151 = dom151 ? lib::il2cpp_find_class(dom151, "", "bl_CreateGame") : NULL;
            if (cgKls151)
            {
                DobbyHook((void *)(libaddress + RVA_CreateGame_Awake151), (void *)_cg_Awake151, (void **)&cg_Awake151);
                LOGI("[Room151] bl_CreateGame hook installed kls=%p", (void *)cgKls151);
            }
            else LOGI("[Room151] bl_CreateGame class not found");
        }
        if (libaddress) // [cam147] learn real spawn ids from the game's own build/NPC spawns
        {
            DobbyHook((void *)(libaddress + RVA_BuildManager_SpawnObjectMC147), (void *)_bm_SpawnMC147, (void **)&bm_SpawnMC147);
            DobbyHook((void *)(libaddress + RVA_BuildManager_SpawnNPC147), (void *)_bm_SpawnNPC147, (void **)&bm_SpawnNPC147);
        }
        if (PhotonNetwork_RaiseEventInternal != NULL)
            DobbyHook((void*)PhotonNetwork_RaiseEventInternal->methodPointer, (void*)_RaiseEvent, (void**)&RaiseEvent);

        auto ConnectUsingSettings = lib::il2cpp_find_method(runtime->domain, "Photon.Pun", "PhotonNetwork", "ConnectUsingSettings", 2);
        if (ConnectUsingSettings)
            DobbyHook((void *)ConnectUsingSettings->methodPointer, (void *)_PhotonNetwork_ConnectUsingSettings, (void **)&PhotonNetwork_ConnectUsingSettings);
    }

    // auto UnityAction = lib::il2cpp_find_class("UnityEngine.Events", "UnityAction");
    // if (UnityAction != NULL)
    // {
    //     auto actor = lib::il2cpp_find_method(UnityAction, ".ctor", 2);
    //
    //     auto nu = il2cpp_object_new(Object_class);
    //     auto action = il2cpp_object_new(UnityAction);
    //     invoke<Il2CppObject*>(actor, action, nu, il2cpp_value_box(IntPtr, (void*)&MySceneLoadedCallback));
    //
    //     invoke<Il2CppObject*>(SceneManager_add_sceneLoaded, NULL, action);
    // }
}

/*
#include <sys/stat.h>
uint32_t filter_method_il2cpp_domain_get(uint32_t address, uint8_t* buffer, uint8_t* bytearray, size_t size)
{
	for (size_t i = 0; i < size; i += 4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t *>(bytearray + i);
		if (!(IS_BL(instr)))
			continue;

        Branch branch = pattern_load_b(instr);

		return (address + (uint32_t)i) + 8 + branch.offset;
	}

	return 0x0;
}

uint32_t scan_il2cpp_domain_get(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	size_t buffer_size = size + (4 * 100);

	uint8_t pattern[] = { 0x0C, 0x40, 0x96, 0xE5, 0x10, 0x60, 0x86, 0xE2, 0x94, 0xA0, 0xFE, 0xEB };

	uint32_t offset = pattern_scan(buffer + address , buffer_size, pattern, "xxxxxxxx????", filter_method_il2cpp_domain_get);
	if (!offset)
		return 0x0;

	return address + offset;
}

// il2cpp_thread_current
uint32_t scan_method_il2cpp_thread_current(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	size_t buffer_size = size + (4 * 10);

	uint8_t pattern[] = { 0x08, 0x00, 0x9F, 0xE5, 0x00, 0x00, 0x9F, 0xE7, 0x00, 0x00, 0x90, 0xE5 };
	
	for (size_t i = 0; i < size; i += 4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(byearray + i);

		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		return (address + (uint32_t)i) + 8 + branch.offset;
	}
	
	return 0x0;
}

// il2cpp_thread_attach
uint32_t scan_il2cpp_thread_attach(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	size_t stream_size = 4 * 14;

	std::vector<uint8_t> pattern = { 0x70, 0x40, 0x2D, 0xE9, 0x00, 0x40, 0xA0, 0xE1};

	size_t buffer_size = pattern.size() * (4 * 100);

	for (size_t i = 0; i < stream_size; i+=4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));

		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		uint32_t offset = (address + (uint32_t)i) + 8 + branch.offset;

		uint32_t isOk = pattern_scan(buffer + offset, buffer_size, pattern.data(), "xxxxxxxx", NULL);
		if (isOk)
			return offset;
	}

	return 0x0;
}

// il2cpp_domain_get_assemblies
uint32_t scan_il2cpp_domain_get_assemblies(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0x04, 0x00, 0x9F, 0xE5, 0x00, 0x00, 0x8F, 0xE0, 0x1E, 0xFF, 0x2F, 0xE1, 0x04, 0xEA, 0xAC, 0x05 };

	size_t buffer_size = pattern.size() + (4 * 4);

	size_t size_func = size + (4 * 2);
	for (size_t i = 0; i < size_func; i += 4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		uint32_t offset = (address + i) + 8 + branch.offset;

		uint32_t isOk = pattern_scan(buffer + ((address + i) + branch.offset), buffer_size, pattern.data(), "xxxxxxxxxxxx", NULL);
		if (isOk)
			return address;
	}

	return 0;
}

uint32_t scan_il2cpp_image_get_class(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0xD2, 0xD5, 0x00, 0xEA };
	std::vector<uint8_t> pattern2 = { 0x18, 0x00, 0x90, 0xE5, 0x00, 0x00, 0x90, 0xE5 };

	size_t buffer_size = pattern.size() + (4 * 1);

	size_t size_func = size + (4 * 2);
	for (size_t i = 0; i < size_func; i += 4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		// next block method
		uint32_t offset = (address + i) + 8 + branch.offset;

		uint32_t instr2 = *reinterpret_cast<uint32_t*>(buffer + offset);
		if (!(IS_B(instr2)))
			continue;

		Branch branch2 = pattern_load_b(instr2);

		uint32_t offset2 = offset + 8 + branch2.offset;

		uint32_t found = address;
		for (size_t j = 0; j < pattern2.size(); j++)
		{
			if (buffer[offset2 + j] != pattern2[j])
			{
				found = 0x0;
				break;
			}
		}

		if (!found)
			continue;

        return found;
	}

	return 0;
}

uint32_t scan_il2cpp_class_get_fields(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	uint8_t bl_found = 0;

	size_t func_size_expanded = size + (4 * 11);
	for (size_t i = 0; i < func_size_expanded; i++)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		if (bl_found > 0)
			return 0x0;
		bl_found++;

		Branch branch = pattern_load_b(instr);

		return (address + (uintptr_t)i) + 8 + branch.offset;
	}

	return 0;
}

uint32_t scan_il2cpp_class_get_methods(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	size_t func_size_expanded = size + (4 * 2);
	for (size_t i = 0; i < func_size_expanded; i++)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		return (address + (uintptr_t)i) + 8 + branch.offset;
	}

	return 0;
}

uint32_t scan_il2cpp_type_get_object(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	return address;
}

uint32_t scan_il2cpp_class_from_il2cpp_type(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	return address;
}

uint32_t scan_il2cpp_class_get_method_from_name(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	return address;
}

uint32_t scan_il2cpp_runtime_invoke(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	return address;
}

uint32_t scan_il2cpp_value_box(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
    uint8_t foundcount = 0;

    size_t func_size_expanded = size + (4 * 5);
    for (size_t i=0;i<func_size_expanded;i+=4)
    {
        uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
        if (!(IS_BL(instr)))
            continue;

        if (foundcount == 0)
        {
            foundcount++;
            continue;
        }


        Branch branch = pattern_load_b(instr);

        uint32_t offset = (address + i) + 8 + branch.offset;

        return offset;
    }
	return 0x0;
}

uint32_t scan_il2cpp_init(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
    return address;
}


uint32_t scan_il2cpp_string_new(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
    std::vector<uint8_t> pattern = { 0xf0, 0x4b, 0x2d, 0xe9, 0x08, 0xd0, 0x4d, 0xe2, 0x02, 0x60, 0x81, 0xe0, 0x04, 0x40, 0x8d, 0xe2, 0x00, 0x90, 0xa0, 0xe1 };
    
    size_t func_size_expanded = size + (4 * 10);
    for (size_t i=0;i<func_size_expanded;i+=4)
    {
        uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
        if (!(IS_BL(instr)))
            continue;

        Branch branch = pattern_load_b(instr);

        uint32_t offset = (address + i) + 8 + branch.offset;

        uint8_t found = 1;

        for (size_t j=0;j<pattern.size();j++)
        {
            if (buffer[offset + j] != pattern[j])
            {
                found = 0;
                break;
            }
        }

        if (found)
            return address;
    }
    return 0x0;
}

uint32_t scan_il2cpp_object_new(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
    return address;
}

uint32_t scan_il2cpp_method_get_param_name(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
    std::vector<uint8_t> pattern { 0x2f, 0x20, 0xd0, 0xe5, 0x00, 0x10, 0xa0, 0xe1, 0x00, 0x00, 0xa0, 0xe3 };

    uint8_t fcount = 0;

    size_t func_size_expanded = size + (4 * 6);
    for (size_t i=0;i<func_size_expanded;i++)
    {
        uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
        if (!(IS_BL(instr)))
            continue;

        if (fcount < 1)
        {
            fcount++;
            continue;
        }

        Branch branch = pattern_load_b(instr);

        uint32_t offset = (address + i) + 8 + branch.offset;

        uint8_t found = 1;
        for (size_t j=0;j<pattern.size();j++)
        {
            if (buffer[offset + j] != pattern[j])
            {
                found = 0;
                break;
            }
        }

        if (found)
            return address;
    }
    return 0x0;
}

uintptr_t scan_il2cpp_array_new(uintptr_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0x00, 0x20, 0xA0, 0xE3 };

	size_t funsize = size + (4 * 4);
	for (size_t i = 0; i < funsize; i++)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		uintptr_t offset = (address + i) + 8 + branch.offset;

		uintptr_t found = address;
		for (size_t j = 0; j < pattern.size(); j++)
		{
			if (buffer[offset + j] != pattern[j])
			{
				found = 0x0;
				break;
			}
		}

		if (found)
            return address;
	}

	return 0x0;
}

uintptr_t scan_il2cpp_field_static_get_value(uintptr_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0x00, 0x20, 0xA0, 0xE3 };

	for (size_t i = 0; i < size; i++)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		uintptr_t offset = (address + i) + 8 + branch.offset;

		uintptr_t found = address;
		for (size_t j = 0; j < pattern.size(); j++)
		{
			if (buffer[offset + j] != pattern[j])
			{
				found = 0x0;
				break;
			}
		}

		if (found)
            return offset;
	}
	return 0x0;
}

uintptr_t scan_il2cpp_thread_detach(uintptr_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0x10, 0x40, 0x2D, 0xE9 };

	for (size_t i = 0; i < size; i+=4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);

		uintptr_t offset = (address + i) + 8 + branch.offset;

		uintptr_t found = address;
		for (size_t j = 0; j < pattern.size(); j++)
		{
			if (buffer[offset + j] != pattern[j])
			{
				found = 0x0;
				break;
			}
		}

		if (found)
            return address;
	}
	
	return 0x0;
}

uint32_t scan_il2cpp_object_get_virtual_method(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0x70, 0x40, 0x2D, 0xE9, 0x01, 0x60, 0xA0, 0xE1 };

	size_t funcexpanded = size + (4 * 17);
	for (size_t i = 0; i < funcexpanded; i+=4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));
		if (!(IS_BL(instr)))
			continue;

		Branch branch = pattern_load_b(instr);
		if (!branch.L)
			continue;

		uintptr_t offset = (address + i) + 8 + branch.offset;
		
		uintptr_t found = offset;
		for (size_t j = 0; j < pattern.size(); j++)
		{
			if (buffer[offset + j] != pattern[j])
			{
				found = 0x0;
				break;
			}
		}

		if (found)
			return found;
	}
	
	return 0x0;
}

uint32_t scan_il2cpp_field_static_set_value(uint32_t address, uint8_t* buffer, uint8_t* byearray, size_t size)
{
	std::vector<uint8_t> pattern = { 0x30, 0x48, 0x2D, 0xE9 };

	for (size_t i = 0; i < size; i+=4)
	{
		uint32_t instr = *reinterpret_cast<uint32_t*>(buffer + (address + i));

		uint32_t op = (instr >> 25) & 0x7;
		if (op != 0b101)
			continue;

		Branch branch = pattern_load_b(instr);

		uint32_t offset = (address + i) + 8 + branch.offset;

		uintptr_t found = offset;
		for (size_t j = 0; j < pattern.size(); j++)
		{
			if (buffer[offset + j] != pattern[j])
			{
				found = 0x0;
				break;
			}
		}

		if (found)
			return address;
	}
	
	return 0x0;
}
*/
static void il2cpp_find_offset(uint8_t* buffer, size_t lenght)
{
    /*
    {
        const char* fun_hex = "\x70\x40\x2D\xE9\x00\x50\xA0\xE1\x08\x00\x90\xE5\x01\x40\xA0\xE1\x00\x00\x00\x00 xxxxxxxxxxxxxxxx????";

        Offset.il2cpp_field_static_set_value = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_field_static_set_value);

        if (Offset.il2cpp_field_static_set_value)
        {
            LOGD("il2cpp_field_static_set_value: %X\n", Offset.il2cpp_field_static_set_value);
        }
    }

    {
        const char* fun_hex = "\xF0\x4B\x2D\xE9\x08\xD0\x4D\xE2\x00\x40\xA0\xE1 xxxxxxxxxxxx";

        Offset.il2cpp_object_get_virtual_method = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_object_get_virtual_method);

        if (Offset.il2cpp_object_get_virtual_method)
        {
            LOGD("il2cpp_object_get_virtual_method: %X\n", Offset.il2cpp_object_get_virtual_method);
        }
    }
    {
        const char* fun_hex = "\x00\x48\x2D\xE9\x00\x10\xA0\xE3\x00\x00\x00\x00\x00\x48\xBD\xE8 xxxxxxxx????xxxx";

        Offset.il2cpp_thread_detach = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_thread_detach);

        if (Offset.il2cpp_thread_detach)
        {
            LOGD("il2cpp_thread_detach: %X\n", Offset.il2cpp_thread_detach);
        }
    }
    {
        const char* fun_hex = "\x00\x00\xA0\xE3\x04\x10\x8D\xE2\x04\x00\x8D\xE5\x05\x00\xA0\xE1\x00\x00\x00\x00 xxxxxxxxxxxxxxxx????";

        Offset.il2cpp_field_static_get_value = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_field_static_get_value);

        if (Offset.il2cpp_field_static_get_value)
        {
            LOGD("il2cpp_field_static_get_value: %X\n", Offset.il2cpp_field_static_get_value);
        }
    }

    {
        const char* fun_hex = "\x10\x40\x2D\xE9\x01\x40\xA0\xE1\x01\x10\xA0\xE3 xxxxxxxxxxxx";

        Offset.il2cpp_array_new = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_array_new);

        if (Offset.il2cpp_array_new)
        {
            LOGD("il2cpp_array_new: %X\n", Offset.il2cpp_array_new);
        } 

    }

    // il2cpp_method_get_param_name
    {
        const char* fun_hex = "\x30\x48\x2d\xe9\x10\xd0\x4d\xe2\x01\x40\xa0\xe1\x2e\x10\xd0\xe5\x00\x50\xa0\xe3\x04\x00\x51\xe1\x0b\x00\x00\x9a\x2f\x10\xd0\xe5\x02\x00\x11\xe3\x00\x00\x00\x0a xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_method_get_param_name = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_method_get_param_name);

        if (Offset.il2cpp_method_get_param_name)
        {
            LOGI("il2cpp_method_get_param_name: %X\n", Offset.il2cpp_method_get_param_name);
        }
    }

    // il2cpp_object_new
    {
        const char* fun_hex = "\xF0\x48\x2D\xE9\x00\x40\xA0\xE1\xFC\x7A\xFF\xEB\x30\x00\x94\xE5 xxxxxxxx????xxxx";

        Offset.il2cpp_object_new = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_object_new);

        if (Offset.il2cpp_object_new)
        {
            LOGI("il2cpp_object_new: %X\n", Offset.il2cpp_object_new);
        }
    }
    
    // il2cpp_string_new
    {
        const char* fun_hex = "\x10\x40\x2d\xe9\x00\x40\xa0\xe1\xe7\xa0\x6c\xeb\x00\x10\xa0\xe1\x04\x00\xa0\xe1 xxxxxxxx????xxxxxxxx";

        Offset.il2cpp_string_new = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_string_new);

        if (Offset.il2cpp_string_new)
        {
            LOGI("il2cpp_string_new: %X\n", Offset.il2cpp_string_new);
        }
    }

    // il2cpp_init
    {
        const char* fun_hex = "\x10\x40\x2d\xe9\x18\x10\x9f\xe5\x00\x40\xa0\xe1\x06\x00\xa0\xe3\x01\x10\x8f\xe0 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_init = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_init);

        if (Offset.il2cpp_init)
        {
            LOGI("il2cpp_init: %X\n", Offset.il2cpp_init);
        }
    }

    // il2cpp_value_box
    {
        const char* fun_hex = "\x00\x48\x2d\xe9\x08\xd0\x4d\xe2\x08\x00\x90\xe5\x01\x10\xa0\xe3\x04\x30\x8d\xe5 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_value_box = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_value_box);

        if (Offset.il2cpp_value_box)
        {
            LOGI("il2cpp_value_box: %X\n", Offset.il2cpp_value_box);
        }
    }

    // il2cpp_runtime_invoke
    {
        const char* fun_hex = "\xf0\x48\x2d\xe9\x00\x00\x53\xe3\x00\x70\xa0\xe1\x03\x40\xa0\xe1\x00\x00\xa0\x13 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_runtime_invoke = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_runtime_invoke);

        if (Offset.il2cpp_runtime_invoke)
        {
            LOGI("il2cpp_runtime_invoke: %X\n", Offset.il2cpp_runtime_invoke);
        }
    }

    // il2cpp_class_get_method_from_name
    {
        const char* fun_hex = "\xf0\x4f\x2d\xe9\x0c\xd0\x4d\xe2\x03\x90\xa0\xe1\x02\x50\xa0\xe1\x01\x60\xa0\xe1 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_class_get_method_from_name = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_class_get_method_from_name);

        if (Offset.il2cpp_class_get_method_from_name)
        {
            LOGI("il2cpp_class_get_method_from_name: %X\n", Offset.il2cpp_class_get_method_from_name);
        }
    }

    // il2cpp_type_get_name
    {
        const char* fun_hex = "\x70\x40\x2d\xe9\x04\x60\x90\xe5\x00\x40\xa0\xe1\x01\x50\xa0\xe1\x56\x08\xe7\xe7 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_class_from_il2cpp_type = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_class_from_il2cpp_type);

        if (Offset.il2cpp_class_from_il2cpp_type)
        {
            LOGI("il2cpp_class_from_il2cpp_type: %X\n", Offset.il2cpp_class_from_il2cpp_type);
        }
    }

    // il2cpp_type_get_object
    {
        const char* fun_hex = "\x00\x48\x2D\xE9\x08\xD0\x4D\xE2\x04\x00\x8D\xE5\x00\x00\xA0\xE3\x00\x00\x8D\xE5 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_type_get_object = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_type_get_object);

        if (Offset.il2cpp_type_get_object)
        {
            LOGI("il2cpp_type_get_object: %X\n", Offset.il2cpp_type_get_object);
        }
    }

    // il2cpp_class_get_methods
    {
        const char* fun_hex = "\xF0\x41\x2D\xE9\x08\xD0\x4D\xE2\x04\x10\x8D\xE2\x00\x80\xA0\xE3\x00\x50\xA0\xE1 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_class_get_methods = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_class_get_methods);

        if (Offset.il2cpp_class_get_methods)
        {
            LOGI("il2cpp_class_get_methods: %X\n", Offset.il2cpp_class_get_methods);
        }
    }

    // il2cpp_class_get_fields
    {
        const char* fun_hex = "\xF0\x47\x2D\xE9\x08\xD0\x4D\xE2\x00\x80\xA0\xE1\x00\x00\x90\xE5\x00\x60\xA0\xE3 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_class_get_fields = find_pattern(buffer, lenght,
            fun_hex,
            scan_il2cpp_class_get_fields);

        if (Offset.il2cpp_class_get_fields)
        {
            LOGI("il2cpp_class_get_fields: %X\n", Offset.il2cpp_class_get_fields);
        }
    }

	// il2cpp_image_get_class
	{
		const char* fun_hex = "\x00\x48\x2D\xE9\x00\x00\x00\xEB\x00\x48\xBD\xE8\x00\x00\x00\xEA xxxx???xxxxx???x";

		Offset.il2cpp_image_get_class = find_pattern(buffer, lenght,
			fun_hex,
			scan_il2cpp_image_get_class);

		if (Offset.il2cpp_image_get_class)
		{
			LOGI("il2cpp_image_get_class: %X\n", Offset.il2cpp_image_get_class);
		}
	}

    // il2cpp_domain_get
    {
        const char* fun_hex = "\xF0\x4B\x2D\xE9\x9C\x70\x9F\xE5\x00\x90\xA0\xE1\x07\x70\x9F\xE7\x00\x00\x57\xE3 xxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_domain_get = find_pattern(buffer, lenght,
                                                   fun_hex,
                                                   scan_il2cpp_domain_get);

        if (Offset.il2cpp_domain_get)
        {
            LOGI("il2cpp_domain_get: %X\n", Offset.il2cpp_domain_get);
        }
    }


    // il2cpp_thread_current
    {
        const char* fun_hex = "\x10\x40\x2D\xE9\x00\x40\xA0\xE1\x00\x00\x00\x00\x00\x00\x84\xE5 xxxxxxxx????xxxx";

        // il2cpp_domain_get
        Offset.il2cpp_thread_current = find_pattern(buffer, lenght,
                                                       fun_hex,
                                                       scan_method_il2cpp_thread_current);

        if (Offset.il2cpp_thread_current)
        {
            LOGI("il2cpp_thread_current: %X\n", Offset.il2cpp_thread_current);
        }
    }

    // il2cpp_thread_attach
    {
        const char* fun_hex = "\x10\x40\x2D\xE9\x00\x40\xA0\xE1\x2C\x00\x9F\xE5\x00\x10\xA0\xE3\x00\x00\x9F\xE7\x00\x10\x84\xE5\x00\x00\x90\xE5 xxxxxxxxxxxxxxxxxxxxxxxxxxxx";

        Offset.il2cpp_thread_attach = find_pattern(buffer, lenght,
                                                      fun_hex,
                                                      scan_il2cpp_thread_attach);

        if (Offset.il2cpp_thread_attach)
        {
            LOGI("il2cpp_thread_attach: %X\n", Offset.il2cpp_thread_attach);
        }
    }

    // il2cpp_domain_get_assemblies
    {
        const char* fun_hex = "\x10\x40\x2D\xE9\x01\x40\xA0\xE1\x00\x00\x00\x00 xxxxxxxx????";

        Offset.il2cpp_domain_get_assemblies = find_pattern(buffer, lenght,
                                                              fun_hex,
                                                              scan_il2cpp_domain_get_assemblies);

        if (Offset.il2cpp_domain_get_assemblies)
        {
            LOGI("il2cpp_domain_get_assemblies: %X\n", Offset.il2cpp_domain_get_assemblies);
        }
    }
    */
    // 1.9.66: il2cpp_* API addresses are resolved by symbol name (dlsym)
    // in il2cpp_registry_api(); the old hard-coded 32-bit offsets are gone.
}

static void il2cpp_find_api(const char* path)
{
    il2cpp_find_offset(nullptr, 0);
    /*
    size_t lenght;
    uint8_t* buffer = pattern_load(path, &lenght);
    if (buffer == NULL)
    {
        LOGE("[!] Fail to load il2cpp: %s", strerror(errno));
        return;
    }

    il2cpp_find_offset(buffer, lenght);

    pattern_unload(buffer);
    */
}

#include <android/input.h>

jboolean (*nativeInjectEvent)(JNIEnv*, jobject, jobject, jint);
// v6: exactly one of the two hook paths (RegisterNatives intercept or direct
// libunity RVA hook) may install the nativeInjectEvent hook.
static std::atomic<bool> s_NativeInjectHooked = false;
static std::mutex s_NativeInjectHookMutex;
jboolean _nativeInjectEvent(JNIEnv* env, jobject instance, jobject event, jint aa)
{
    if (!nativeInjectEvent)
        return JNI_FALSE;

    // v5: (re)resolve MotionEvent class/methods defensively; a failed
    // first FindClass must not poison the static for the whole session.
    static jclass motionEventClass = nullptr;
    static jmethodID id_getActionMasked = nullptr;
    static jmethodID id_getX = nullptr;
    static jmethodID id_getY = nullptr;
    static jmethodID id_getButtonState = nullptr;
    static jmethodID id_getAxisValue = nullptr;
    if (motionEventClass == nullptr)
    {
        jclass cls = env->FindClass("android/view/MotionEvent");
        if (cls == nullptr)
        {
            if (env->ExceptionCheck()) env->ExceptionClear();
            return nativeInjectEvent(env, instance, event, aa);
        }
        motionEventClass = (jclass)env->NewGlobalRef(cls);
        id_getActionMasked = env->GetMethodID(motionEventClass, "getActionMasked", "()I");
        id_getX = env->GetMethodID(motionEventClass, "getX", "(I)F");
        id_getY = env->GetMethodID(motionEventClass, "getY", "(I)F");
        id_getButtonState = env->GetMethodID(motionEventClass, "getButtonState", "()I");
        id_getAxisValue = env->GetMethodID(motionEventClass, "getAxisValue", "(II)F");
        if (env->ExceptionCheck()) env->ExceptionClear();
    }

    if (!env->IsInstanceOf(event, motionEventClass))
        return nativeInjectEvent(env, instance, event, aa);

    if (s_InitializeGUI && event)
    {
        ImGuiIO& io = ImGui::GetIO();

        std::lock_guard<std::mutex> lock(imgui_input_mutex);
        int action = env->CallIntMethod(event, id_getActionMasked);
        if (env->ExceptionCheck()) { env->ExceptionClear(); return nativeInjectEvent(env, instance, event, aa); }
        {
            static std::atomic<int> s_touchLogCount{0};
            int n = s_touchLogCount.fetch_add(1);
            if (n < 8)
                LOGI("[+] injectTouch #%d action=%d x=%.1f y=%.1f disp=%.0fx%.0f", n, action,
                     (double)env->CallFloatMethod(event, id_getX, 0),
                     (double)env->CallFloatMethod(event, id_getY, 0),
                     (double)io.DisplaySize.x, (double)io.DisplaySize.y);
        }
        switch (action)
        {
            case AMOTION_EVENT_ACTION_DOWN:
            case AMOTION_EVENT_ACTION_POINTER_DOWN:
            case AMOTION_EVENT_ACTION_UP:
            case AMOTION_EVENT_ACTION_POINTER_UP:
            case AMOTION_EVENT_ACTION_CANCEL:
            {
                float x = env->CallFloatMethod(event, id_getX, 0);
                float y = env->CallFloatMethod(event, id_getY, 0);

                io.AddMousePosEvent(x, y);
                io.AddMouseButtonEvent(0, action == AMOTION_EVENT_ACTION_DOWN || action == AMOTION_EVENT_ACTION_POINTER_DOWN);
                io.AddMouseSourceEvent(ImGuiMouseSource_TouchScreen);
                break;
            }
            case AMOTION_EVENT_ACTION_BUTTON_PRESS:
            case AMOTION_EVENT_ACTION_BUTTON_RELEASE:
            {
                int32_t button_state = env->CallIntMethod(event, id_getButtonState);
                io.AddMouseButtonEvent(0, (button_state & AMOTION_EVENT_BUTTON_PRIMARY) != 0);
                io.AddMouseButtonEvent(1, (button_state & AMOTION_EVENT_BUTTON_SECONDARY) != 0);
                io.AddMouseButtonEvent(2, (button_state & AMOTION_EVENT_BUTTON_TERTIARY) != 0);
                io.AddMouseSourceEvent(ImGuiMouseSource_Mouse);
                break;
            }
            case AMOTION_EVENT_ACTION_HOVER_MOVE:
            case AMOTION_EVENT_ACTION_MOVE:
            {
                float x = env->CallFloatMethod(event, id_getX, 0);
                float y = env->CallFloatMethod(event, id_getY, 0);
                io.AddMousePosEvent(x, y);
                break;
            }
            case AMOTION_EVENT_ACTION_SCROLL:
            {
                 float scrollX = env->CallFloatMethod(event, id_getAxisValue, AMOTION_EVENT_AXIS_HSCROLL, 0);
                 float scrollY = env->CallFloatMethod(event, id_getAxisValue, AMOTION_EVENT_AXIS_VSCROLL, 0);
                 io.AddMouseWheelEvent(scrollX, scrollY);
                 break;
            }
            default:
                break;
        }
        
        if (io.WantCaptureMouse)
            return JNI_TRUE; 
    }

    return nativeInjectEvent(env, instance, event, aa);
}

static std::atomic<bool> s_Il2CppLoadStarted = false; // patched: dedup _load hook vs maps watcher

static void LoadIl2CppFromPath(const std::string& il2cpppath)
{
    if (s_Il2CppLoadStarted.exchange(true))
        return; // already loading/loaded

    LOGI("[+] Loading il2cpp from %s", il2cpppath.c_str());

    void* handle = dlopen(il2cpppath.c_str(), RTLD_LAZY | RTLD_NODELETE);
    if (handle == NULL)
    {
        LOGE("[!] dlopen libil2cpp failed");
        s_Il2CppLoadStarted = false; // allow watcher retry
        return;
    }
    g_il2cpp_handle = handle;

    void* addr = dlsym(handle, "JNI_OnLoad");
    if (addr == NULL)
    {
        LOGE("[!] Fail to get symbol address.");
        return;
    }

    Dl_info info;
    if (!dladdr(addr, &info))
    {
        LOGE("[!] Fail to get symbol info.");
        return;
    }

    libaddress = (uintptr_t)info.dli_fbase;

    std::this_thread::sleep_for(std::chrono::seconds(5));

    il2cpp_find_api(il2cpppath.c_str());

    LOGI("[+] Library loaded: %x BUILD-REPACK85", libaddress);

    Il2CppLoad();

    s_WaitingForLoad = 0;
}

static void ThreadLoadIl2Cpp(std::string nativeLibraryDir)
{
    LOGI("[+] Waiting for il2cpp...");

    auto il2cpppath = nativeLibraryDir + "/libil2cpp.so";

    {
        void* handle;
        while ((handle = dlopen(il2cpppath.c_str(), RTLD_LAZY | RTLD_NODELETE)) == NULL)
            std::this_thread::sleep_for(std::chrono::seconds(1));
    }

    LoadIl2CppFromPath(il2cpppath);
}

// patched: fallback watcher. If the Unity _load hook is missed (mod loaded
// after Unity registered its natives), poll /proc/self/maps for libil2cpp
// and load directly.
uintptr_t findLibrary(const char* libname, const char* perm, std::string& path); // fwd (defined below)

static void ThreadWatchIl2Cpp()
{
    LOGI("[+] Watcher: polling for libil2cpp.so in maps...");
    while (!s_Il2CppLoadStarted)
    {
        std::string path;
        if (findLibrary("libil2cpp.so", "r--p", path) != 0 && !path.empty())
        {
            LOGI("[+] Watcher: libil2cpp found at %s", path.c_str());
            LoadIl2CppFromPath(path);
            break;
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(500));
    }
    LOGI("[+] Watcher: done (started=%d)", (bool)s_Il2CppLoadStarted);
}

jboolean (*load)(JNIEnv *env, jclass clazz, jstring str);
jboolean _load(JNIEnv *env, jclass clazz, jstring str)
{
    jboolean result = load(env, clazz, str);
    if (result)
    {
        const char* nativeLibraryDir = env->GetStringUTFChars(str, NULL);

        std::thread thread(&ThreadLoadIl2Cpp, std::string(nativeLibraryDir));
        thread.detach();

        env->ReleaseStringUTFChars(str, nativeLibraryDir);
    }
    return result;
}

jint (*RegisterNatives)(JNIEnv*, jclass, const JNINativeMethod*, jint);
jint _RegisterNatives(JNIEnv *env, jclass clazz, const JNINativeMethod* methods, jint nMethods)
{
    for (jint i=0;i<nMethods;i++)
    {
        JNINativeMethod *method = (JNINativeMethod*)methods + i;
        if (strcmp(method->name, "load") == 0)
            DobbyHook(method->fnPtr, (void*)_load, (void**)&load);

		if (strcmp(method->name, "nativeInjectEvent") == 0)
        {
            std::lock_guard<std::mutex> guard(s_NativeInjectHookMutex);
            if (!s_NativeInjectHooked.load())
            {
                int rc = DobbyHook(method->fnPtr, (void*)_nativeInjectEvent, (void**)&nativeInjectEvent);
                LOGI("[+] nativeInjectEvent hook (RegisterNatives): fnPtr=%p rc=%d", method->fnPtr, rc);
                if (rc == 0 && nativeInjectEvent != nullptr)
                    s_NativeInjectHooked = true;
            }
        }
    }

    return RegisterNatives(env, clazz, methods, nMethods);
}


static void MeccaStyle()
{
    // OctoHook 1.9.66: strictly monochrome UI (black / white / gray only).
    ImGuiStyle& style = ImGui::GetStyle();
    ImVec4* colors = style.Colors;

    style.WindowRounding = 12.0f;
    style.FrameRounding = 6.0f;
    style.WindowBorderSize = 1.0f;
    style.FrameBorderSize = 1.0f;

    // Safety net: remove any chroma left by StyleColorsDark(), including
    // elements not listed explicitly below (headers, scrollbars, nav, plots).
    for (int i = 0; i < ImGuiCol_COUNT; i++)
    {
        ImVec4& c = colors[i];
        float lum = c.x * 0.2126f + c.y * 0.7152f + c.z * 0.0722f;
        c.x = c.y = c.z = lum;
    }

    colors[ImGuiCol_Text] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_TextDisabled] = ImVec4(0.55f, 0.55f, 0.55f, 0.80f);
    colors[ImGuiCol_WindowBg] = ImVec4(0.00f, 0.00f, 0.00f, 0.88f);
    colors[ImGuiCol_ChildBg] = ImVec4(0.05f, 0.05f, 0.05f, 0.90f);
    colors[ImGuiCol_PopupBg] = ImVec4(0.03f, 0.03f, 0.03f, 0.94f);
    colors[ImGuiCol_Border] = ImVec4(0.45f, 0.45f, 0.45f, 0.55f);
    colors[ImGuiCol_BorderShadow] = ImVec4(0.00f, 0.00f, 0.00f, 0.00f);

    colors[ImGuiCol_FrameBg] = ImVec4(0.10f, 0.10f, 0.10f, 1.00f);
    colors[ImGuiCol_FrameBgHovered] = ImVec4(0.22f, 0.22f, 0.22f, 1.00f);
    colors[ImGuiCol_FrameBgActive] = ImVec4(0.38f, 0.38f, 0.38f, 1.00f);

    // Draggable title bar: black/gray instead of the old colored bar.
    colors[ImGuiCol_TitleBg] = ImVec4(0.08f, 0.08f, 0.08f, 1.00f);
    colors[ImGuiCol_TitleBgActive] = ImVec4(0.28f, 0.28f, 0.28f, 1.00f);
    colors[ImGuiCol_TitleBgCollapsed] = ImVec4(0.05f, 0.05f, 0.05f, 1.00f);
    colors[ImGuiCol_MenuBarBg] = ImVec4(0.08f, 0.08f, 0.08f, 1.00f);

    colors[ImGuiCol_ScrollbarBg] = ImVec4(0.00f, 0.00f, 0.00f, 0.35f);
    colors[ImGuiCol_ScrollbarGrab] = ImVec4(0.35f, 0.35f, 0.35f, 0.80f);
    colors[ImGuiCol_ScrollbarGrabHovered] = ImVec4(0.55f, 0.55f, 0.55f, 0.90f);
    colors[ImGuiCol_ScrollbarGrabActive] = ImVec4(0.85f, 0.85f, 0.85f, 1.00f);

    colors[ImGuiCol_CheckMark] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);

    // Draggable slider thumbs: white.
    colors[ImGuiCol_SliderGrab] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_SliderGrabActive] = ImVec4(0.72f, 0.72f, 0.72f, 1.00f);

    colors[ImGuiCol_Button] = ImVec4(0.14f, 0.14f, 0.14f, 1.00f);
    colors[ImGuiCol_ButtonHovered] = ImVec4(0.30f, 0.30f, 0.30f, 1.00f);
    colors[ImGuiCol_ButtonActive] = ImVec4(0.55f, 0.55f, 0.55f, 1.00f);

    colors[ImGuiCol_Header] = ImVec4(0.16f, 0.16f, 0.16f, 1.00f);
    colors[ImGuiCol_HeaderHovered] = ImVec4(0.32f, 0.32f, 0.32f, 1.00f);
    colors[ImGuiCol_HeaderActive] = ImVec4(0.50f, 0.50f, 0.50f, 1.00f);

    colors[ImGuiCol_Separator] = ImVec4(0.35f, 0.35f, 0.35f, 0.70f);
    colors[ImGuiCol_SeparatorHovered] = ImVec4(0.65f, 0.65f, 0.65f, 0.90f);
    colors[ImGuiCol_SeparatorActive] = ImVec4(0.90f, 0.90f, 0.90f, 1.00f);

    // Draggable/resizable corner grips: white when active.
    colors[ImGuiCol_ResizeGrip] = ImVec4(0.65f, 0.65f, 0.65f, 0.45f);
    colors[ImGuiCol_ResizeGripHovered] = ImVec4(0.85f, 0.85f, 0.85f, 0.65f);
    colors[ImGuiCol_ResizeGripActive] = ImVec4(1.00f, 1.00f, 1.00f, 0.90f);

    colors[ImGuiCol_InputTextCursor] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);

    colors[ImGuiCol_Tab] = ImVec4(0.12f, 0.12f, 0.12f, 1.00f);
    colors[ImGuiCol_TabHovered] = ImVec4(0.38f, 0.38f, 0.38f, 1.00f);
    colors[ImGuiCol_TabSelected] = ImVec4(0.55f, 0.55f, 0.55f, 1.00f);
    colors[ImGuiCol_TabSelectedOverline] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_TabDimmed] = ImVec4(0.06f, 0.06f, 0.06f, 1.00f);
    colors[ImGuiCol_TabDimmedSelected] = ImVec4(0.28f, 0.28f, 0.28f, 1.00f);
    colors[ImGuiCol_TabDimmedSelectedOverline] = ImVec4(0.70f, 0.70f, 0.70f, 1.00f);

    colors[ImGuiCol_PlotLines] = ImVec4(0.85f, 0.85f, 0.85f, 1.00f);
    colors[ImGuiCol_PlotLinesHovered] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_PlotHistogram] = ImVec4(0.55f, 0.55f, 0.55f, 0.80f);
    colors[ImGuiCol_PlotHistogramHovered] = ImVec4(0.80f, 0.80f, 0.80f, 0.90f);

    colors[ImGuiCol_TableHeaderBg] = ImVec4(0.16f, 0.16f, 0.16f, 1.00f);
    colors[ImGuiCol_TableBorderStrong] = ImVec4(0.55f, 0.55f, 0.55f, 1.00f);
    colors[ImGuiCol_TableBorderLight] = ImVec4(0.25f, 0.25f, 0.25f, 1.00f);
    colors[ImGuiCol_TableRowBg] = ImVec4(0.00f, 0.00f, 0.00f, 0.00f);
    colors[ImGuiCol_TableRowBgAlt] = ImVec4(0.08f, 0.08f, 0.08f, 0.50f);

    colors[ImGuiCol_TextLink] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_TextSelectedBg] = ImVec4(0.65f, 0.65f, 0.65f, 0.35f);
    colors[ImGuiCol_TreeLines] = ImVec4(0.45f, 0.45f, 0.45f, 0.70f);
    colors[ImGuiCol_DragDropTarget] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_DragDropTargetBg] = ImVec4(0.50f, 0.50f, 0.50f, 0.30f);
    colors[ImGuiCol_UnsavedMarker] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_NavCursor] = ImVec4(1.00f, 1.00f, 1.00f, 1.00f);
    colors[ImGuiCol_NavWindowingHighlight] = ImVec4(1.00f, 1.00f, 1.00f, 0.80f);
    colors[ImGuiCol_NavWindowingDimBg] = ImVec4(0.00f, 0.00f, 0.00f, 0.50f);
    colors[ImGuiCol_ModalWindowDimBg] = ImVec4(0.00f, 0.00f, 0.00f, 0.55f);
}

static void SetupImGUI(int width, int height)
{
    IMGUI_CHECKVERSION();
    ImGui::CreateContext();

    ImGuiIO & io = ImGui::GetIO();
    io.DisplaySize = ImVec2((float)width, (float)height);

    ImGui::StyleColorsDark();

    ImGui_ImplOpenGL3_Init("#version 100");

    if (std::filesystem::exists("/system/fonts/Roboto-Medium.ttf"))
        io.Fonts->AddFontFromFileTTF("/system/fonts/Roboto-Medium.ttf", 32.0f);
    else if (std::filesystem::exists("/system/fonts/Roboto-Regular.ttf"))
        io.Fonts->AddFontFromFileTTF("/system/fonts/Roboto-Regular.ttf", 32.0f);

    // [cam157] celerity fonts: SF Pro Text Semibold (ui) + SF Pro Bold (titles),
    // FontAwesome merged in for the sidebar / watermark icons.
    {
        static ImVector<ImWchar> rg157;
        if (rg157.empty())
        {
            ImFontGlyphRangesBuilder b;
            b.AddRanges(io.Fonts->GetGlyphRangesDefault());
            b.AddRanges(io.Fonts->GetGlyphRangesCyrillic());
            b.AddText(CEL_CHECK); b.AddText(CEL_XMARK); b.AddText(CEL_CHEV);
            b.AddText(CEL_EYE); b.AddText(CEL_BOLT); b.AddText(CEL_COG);
            b.AddText(CEL_GLOBE); b.AddText(CEL_USERS); b.AddText(CEL_CHART);
            b.AddText(CEL_WIFI); b.AddText(CEL_CLOCK);
            b.AddText(CEL_CROSS); b.AddText(CEL_USER); b.AddText(CEL_STAR);
            b.AddText(CEL_CAR); b.AddText(CEL_WRENCH);
            b.BuildRanges(&rg157);
        }
        ImFontConfig fc;
        fc.FontDataOwnedByAtlas = false;
        fc.OversampleH = 2;
        g_celFont157 = io.Fonts->AddFontFromMemoryTTF((void*)celassets::sftext_ns::SFProText_Semibold,
            (int)celassets::sftext_ns::SFProText_Semibold_size, 16.0f, &fc, rg157.Data);
        ImFontConfig fm;
        fm.FontDataOwnedByAtlas = false;
        fm.MergeMode = true;
        io.Fonts->AddFontFromMemoryTTF((void*)celassets::fa_font, (int)sizeof(celassets::fa_font),
            16.0f, &fm, rg157.Data);
        ImFontConfig fb;
        fb.FontDataOwnedByAtlas = false;
        g_celBold157 = io.Fonts->AddFontFromMemoryTTF((void*)celassets::sfpro_bold,
            (int)celassets::sfpro_bold_size, 22.0f, &fb, rg157.Data);
        ImFontConfig fb2;
        fb2.FontDataOwnedByAtlas = false;
        fb2.MergeMode = true;
        io.Fonts->AddFontFromMemoryTTF((void*)celassets::fa_font, (int)sizeof(celassets::fa_font),
            22.0f, &fb2, rg157.Data);
    }

    MeccaStyle();

    ImGui::GetStyle().ScaleAllSizes(3.0f);
}

ImU32 MedinaColor(float speed, float alpha = 255.0f)
{
    // OctoHook monochrome watermark pulse: grayscale only, no rainbow/blue.
    float time = ImGui::GetTime() * speed;
    float v = 0.72f + 0.28f * (0.5f + 0.5f * sin(time));
    int g = (int)(v * 255.0f);
    return IM_COL32(g, g, g, (int)alpha);
}

EGLBoolean _EglSwapBuffers(EGLDisplay dpy, EGLSurface surface)
{
    g_EglSwapEntries.fetch_add(1); // v7.2: signal Unity finished il2cpp_init
    // patched: in a bare test APK there is no Unity loader, so
    // ThreadLoadIl2Cpp never runs. Grace period for the game loader;
    // if libil2cpp handle never appears, go standalone instead of
    // spinning on the GL thread forever.
    if (s_WaitingForLoad && !s_Standalone)
    {
        static bool standaloneChecked = false;
        if (!standaloneChecked)
        {
            for (int i = 0; i < 5 && s_WaitingForLoad && g_il2cpp_handle == NULL; i++)
                std::this_thread::sleep_for(std::chrono::seconds(1));
            if (s_WaitingForLoad && g_il2cpp_handle == NULL)
                s_Standalone = 1;
            standaloneChecked = true;
        }
        while (s_WaitingForLoad && !s_Standalone)
            std::this_thread::sleep_for(std::chrono::seconds(2));
    }

    if (!s_InitializeGUI)
    {
        EGLint glWidth, glHeight;
        eglQuerySurface(dpy, surface, EGL_WIDTH, &glWidth);
        eglQuerySurface(dpy, surface, EGL_HEIGHT, &glHeight);

        SetupImGUI(glWidth, glHeight);
        s_InitializeGUI = 1;

        LOGI("[+] Attach 'il2cpp' in MainThread.");

        il2cpp_attach();
    }

    _FixForceMainMenuCheck(); // v8i: force MainMenu if boot loader never loads it

    if ((bInitializedLoad || s_Standalone) && s_InitializeGUI) // patched: +standalone
    {
        ImGuiIO & io = ImGui::GetIO();

        // patched: keep DisplaySize in sync with the actual surface (rotation/resize/input mapping)
        {
            EGLint curW = 0, curH = 0;
            if (eglQuerySurface(dpy, surface, EGL_WIDTH, &curW) && eglQuerySurface(dpy, surface, EGL_HEIGHT, &curH) && curW > 0 && curH > 0)
                io.DisplaySize = ImVec2((float)curW, (float)curH);
        }

        ImGui_ImplOpenGL3_NewFrame();
        {
            std::lock_guard<std::mutex> lock(imgui_input_mutex);
            ImGui::NewFrame();
        }

        OnRenderGUI();

        ImDrawList* draw_list = ImGui::GetBackgroundDrawList();
        if (!s_Standalone || !s_WaitingForLoad) // patched: skip ESP in standalone test mode
            OnDrawBackground(draw_list);

        _Tung163Draw(); // [cam163] local-only spinning model
        CelWatermark157(); // [cam157] celerity-style pill watermark

        ImGui::EndFrame();
        ImGui::Render();
        glViewport(0, 0, (int)io.DisplaySize.x, (int)io.DisplaySize.y);
        ImGui_ImplOpenGL3_RenderDrawData(ImGui::GetDrawData());
    }

    return EglSwapBuffers(dpy, surface);
}

// patched: touch bridge for the standalone test APK (no Unity input hook there).
// Java forwards MotionEvent action/coords; feed them into ImGui's input queue.
extern "C"
JNIEXPORT void JNICALL Java_com_test_ssmenu_MainActivity_nativeTouch(JNIEnv* env, jobject thiz, jint action, jfloat x, jfloat y)
{
    std::lock_guard<std::mutex> lock(imgui_input_mutex);
    ImGuiIO& io = ImGui::GetIO();
    io.AddMouseSourceEvent(ImGuiMouseSource_TouchScreen);
    io.AddMousePosEvent(x, y);
    if (action == 0 || action == 5)        // ACTION_DOWN / ACTION_POINTER_DOWN
        io.AddMouseButtonEvent(0, true);
    else if (action == 1 || action == 6)   // ACTION_UP / ACTION_POINTER_UP
        io.AddMouseButtonEvent(0, false);
    // ACTION_MOVE (2): the position event above is enough
}

// patched: install RegisterNatives hook exactly once (from constructor or JNI_OnLoad)
// v5: the old code marked the hook as done before attempting it and used a
// single dlsym(RTLD_DEFAULT, "JNI_GetCreatedJavaVMs") which silently fails
// in the game process (symbol lives in libnativehelper, not reachable that
// way) -- so the hook was never installed and touches never reached ImGui.
// Now: try several sources, log every step, only mark done on success, and
// retry from a background thread until it sticks (must land before Unity
// registers nativeInjectEvent during its JNI_OnLoad).
static std::atomic<bool> s_RegNativesHooked = false;
static bool HookRegisterNativesOnce(JNIEnv* env)
{
    if (env == nullptr || s_RegNativesHooked.load())
        return s_RegNativesHooked.load();
    void* target = (void *)env->functions->RegisterNatives;
    int rc = DobbyHook(target, (void *)_RegisterNatives, (void **)&RegisterNatives);
    LOGI("[+] RegisterNatives hook attempt: target=%p rc=%d", target, rc);
    if (rc == 0 && RegisterNatives != nullptr)
    {
        s_RegNativesHooked = true;
        LOGI("[+] RegisterNatives hooked");
        return true;
    }
    return false;
}

typedef jint (*GetCreatedVMsFn)(JavaVM**, jsize, jsize*);
static JavaVM* AcquireJavaVM()
{
    static GetCreatedVMsFn getVMs = nullptr;
    if (getVMs == nullptr)
    {
        getVMs = (GetCreatedVMsFn)dlsym(RTLD_DEFAULT, "JNI_GetCreatedJavaVMs");
        if (getVMs == nullptr)
        {
            const char* candidates[] = {"libnativehelper.so", "/apex/com.android.runtime/lib64/libnativehelper.so", "libart.so"};
            for (const char* lib : candidates)
            {
                void* h = dlopen(lib, RTLD_LAZY | RTLD_NOLOAD);
                if (h == nullptr) h = dlopen(lib, RTLD_LAZY);
                if (h != nullptr)
                {
                    getVMs = (GetCreatedVMsFn)dlsym(h, "JNI_GetCreatedJavaVMs");
                    if (getVMs != nullptr) break;
                    LOGE("[!] JNI_GetCreatedJavaVMs not in %s: %s", lib, dlerror());
                }
            }
        }
        LOGI("[+] JNI_GetCreatedJavaVMs resolved: %p (err=%s)", (void*)getVMs, getVMs ? "ok" : dlerror());
    }
    if (getVMs == nullptr)
        return nullptr;
    JavaVM* vm = nullptr;
    jsize count = 0;
    if (getVMs(&vm, 1, &count) != JNI_OK || vm == nullptr || count == 0)
        return nullptr;
    return vm;
}


// ---- [music127] MainMenu Music engine: android.media.MediaPlayer via JNI.
// Plays the selected track (looping) while the MainMenu scene is active and
// the game listener is muted (custom track replaces default menu music).
// Survives server round-trips: player is a plain JNI object, tick resumes it
// whenever the menu is active again. Fully inert while the toggle is off.
static jobject g_octoMpPlayer = nullptr;
static jmethodID g_mpMStart = nullptr, g_mpMPause = nullptr, g_mpMIsPlaying = nullptr;
static bool g_octoMpPrepared = false;
static std::string g_octoMpLoadedPath;
static bool g_octoMpMuted = false;
static std::string g_octoSceneName;
static std::mutex g_octoSceneMu;
static void (*g_octoSetVolFn)(float, const MethodInfo*) = nullptr;
static const MethodInfo* g_octoSetVolMi = nullptr;
static bool g_octoListenerTried = false;


static void OctoMusicRecordScene(const std::string& scene)
{
    std::lock_guard<std::mutex> lk(g_octoSceneMu);
    g_octoSceneName = scene;
}
static JNIEnv* OctoMusicEnv()
{
    JavaVM* vm = AcquireJavaVM();
    if (!vm) return nullptr;
    JNIEnv* env = nullptr;
    if (vm->GetEnv((void**)&env, JNI_VERSION_1_6) != JNI_OK || env == nullptr)
    {
        JavaVMAttachArgs args;
        args.version = JNI_VERSION_1_6;
        args.name = (char*)"OctoMusic";
        args.group = nullptr;
        if (vm->AttachCurrentThread(&env, &args) != JNI_OK) return nullptr;
    }
    return env;
}
static bool OctoMusicJniExc(JNIEnv* env, const char* what)
{
    if (!env || !env->ExceptionCheck()) return false;
    LOGE("[Music] JNI exception at %s", what);
    env->ExceptionDescribe();
    env->ExceptionClear();
    return true;
}

// [music129] current Unity activity (local ref) for permission requests.
static jobject OctoMusicActivity(JNIEnv* env)
{
    static jobject s_act = nullptr; // global ref; Unity activity lives for process lifetime
    if (s_act) return s_act;
    jclass atCls = env->FindClass("android/app/ActivityThread");
    if (!atCls) { OctoMusicJniExc(env, "AT FindClass2"); return nullptr; }
    jmethodID mCur = env->GetStaticMethodID(atCls, "currentApplication", "()Landroid/app/Application;");
    jobject app = mCur ? env->CallStaticObjectMethod(atCls, mCur) : nullptr;
    env->DeleteLocalRef(atCls);
    if (!app || OctoMusicJniExc(env, "currentApplication2")) return nullptr;
    jclass appCls = env->GetObjectClass(app);
    jmethodID mGetCL = appCls ? env->GetMethodID(appCls, "getClassLoader", "()Ljava/lang/ClassLoader;") : nullptr;
    jobject cl = mGetCL ? env->CallObjectMethod(app, mGetCL) : nullptr;
    if (appCls) env->DeleteLocalRef(appCls);
    if (!cl || OctoMusicJniExc(env, "getClassLoader")) { env->DeleteLocalRef(app); return nullptr; }
    jclass clCls = env->GetObjectClass(cl);
    jmethodID mLoad = clCls ? env->GetMethodID(clCls, "loadClass", "(Ljava/lang/String;)Ljava/lang/Class;") : nullptr;
    jstring upName = env->NewStringUTF("com.unity3d.player.UnityPlayer");
    jobject upObj = mLoad ? env->CallObjectMethod(cl, mLoad, upName) : nullptr;
    env->DeleteLocalRef(upName);
    if (clCls) env->DeleteLocalRef(clCls);
    env->DeleteLocalRef(cl);
    env->DeleteLocalRef(app);
    if (!upObj || OctoMusicJniExc(env, "loadClass UnityPlayer")) return nullptr;
    jfieldID f = env->GetStaticFieldID((jclass)upObj, "currentActivity", "Landroid/app/Activity;");
    jobject act = f ? env->GetStaticObjectField((jclass)upObj, f) : nullptr;
    env->DeleteLocalRef(upObj);
    if (!act || OctoMusicJniExc(env, "currentActivity2")) return nullptr;
    s_act = env->NewGlobalRef(act);
    env->DeleteLocalRef(act);
    LOGI("[Music] Unity activity resolved via app classloader");
    return s_act;
}
// [music129] scoped-storage media permission (READ_MEDIA_AUDIO on API33+,
// READ_EXTERNAL_STORAGE below). Requests at most once per 4s; returns when
// either is granted (query then works on all Android versions).
static void OctoMusicEnsureMediaPermission()
{
    JNIEnv* env = OctoMusicEnv();
    if (!env) return;
    jobject act = OctoMusicActivity(env);
    if (!act) return;
    jclass ctxCls = env->FindClass("android/content/Context");
    jmethodID mCheck = ctxCls ? env->GetMethodID(ctxCls, "checkSelfPermission", "(Ljava/lang/String;)I") : nullptr;
    auto granted = [&](const char* perm) -> bool {
        if (!mCheck) return false;
        jstring js = env->NewStringUTF(perm);
        jint r = env->CallIntMethod(act, mCheck, js);
        env->DeleteLocalRef(js);
        return !OctoMusicJniExc(env, "checkSelfPermission") && r == 0;
    };
    bool g = granted("android.permission.READ_MEDIA_AUDIO") || granted("android.permission.READ_EXTERNAL_STORAGE");
    if (!g)
    {
        static long s_lastReqMs = 0;
        struct timespec ts;
        clock_gettime(CLOCK_MONOTONIC, &ts);
        long nowMs = (long)ts.tv_sec * 1000L + ts.tv_nsec / 1000000L;
        if (nowMs - s_lastReqMs > 4000)
        {
            s_lastReqMs = nowMs;
            jclass actCls = env->FindClass("android/app/Activity");
            jmethodID mReq = actCls ? env->GetMethodID(actCls, "requestPermissions", "([Ljava/lang/String;I)V") : nullptr;
            if (mReq)
            {
                jclass strCls = env->FindClass("java/lang/String");
                jobjectArray arr = env->NewObjectArray(2, strCls, nullptr);
                jstring p1 = env->NewStringUTF("android.permission.READ_MEDIA_AUDIO");
                jstring p2 = env->NewStringUTF("android.permission.READ_EXTERNAL_STORAGE");
                env->SetObjectArrayElement(arr, 0, p1);
                env->SetObjectArrayElement(arr, 1, p2);
                env->DeleteLocalRef(p1);
                env->DeleteLocalRef(p2);
                if (strCls) env->DeleteLocalRef(strCls);
                env->CallVoidMethod(act, mReq, arr, 4242);
                env->DeleteLocalRef(arr);
                OctoMusicJniExc(env, "requestPermissions");
                LOGI("[Music] requested media permission (READ_MEDIA_AUDIO/EXTERNAL)");
            }
            if (actCls) env->DeleteLocalRef(actCls);
        }
    }
    if (ctxCls) env->DeleteLocalRef(ctxCls);
    // act is a cached global ref (OctoMusicActivity) - must NOT be deleted here
}

// [music128] list audio file paths via MediaStore (no storage permission for
// listing /sdcard/Download on scoped-storage Android versions).
static bool OctoMusicListMediaStoreAudio(std::vector<std::string>& out)
{
    LOGI("[Music] MediaStore query start");
    out.clear();
    JNIEnv* env = OctoMusicEnv();
    if (!env) return false;
    jclass atCls = env->FindClass("android/app/ActivityThread");
    if (!atCls || OctoMusicJniExc(env, "AT FindClass")) return false;
    jmethodID mCur = env->GetStaticMethodID(atCls, "currentApplication", "()Landroid/app/Application;");
    if (!mCur || OctoMusicJniExc(env, "AT currentApplication")) { env->DeleteLocalRef(atCls); return false; }
    jobject app = env->CallStaticObjectMethod(atCls, mCur);
    env->DeleteLocalRef(atCls);
    if (!app || OctoMusicJniExc(env, "AT call")) return false;
    jclass appCls = env->GetObjectClass(app);
    jmethodID mGetRes = env->GetMethodID(appCls, "getContentResolver", "()Landroid/content/ContentResolver;");
    jobject resolver = mGetRes ? env->CallObjectMethod(app, mGetRes) : nullptr;
    if (appCls) env->DeleteLocalRef(appCls);
    env->DeleteLocalRef(app);
    if (!resolver || OctoMusicJniExc(env, "getContentResolver")) return false;
    jclass resCls = env->GetObjectClass(resolver);
    jmethodID mQuery = env->GetMethodID(resCls, "query",
        "(Landroid/net/Uri;[Ljava/lang/String;Ljava/lang/String;[Ljava/lang/String;Ljava/lang/String;)Landroid/database/Cursor;");
    if (!mQuery || OctoMusicJniExc(env, "query mid")) { if (resCls) env->DeleteLocalRef(resCls); env->DeleteLocalRef(resolver); return false; }
    jclass mediaCls = env->FindClass("android/provider/MediaStore$Audio$Media");
    if (!mediaCls || OctoMusicJniExc(env, "MediaStore FindClass")) { env->DeleteLocalRef(resCls); env->DeleteLocalRef(resolver); return false; }
    jfieldID fUri = env->GetStaticFieldID(mediaCls, "EXTERNAL_CONTENT_URI", "Landroid/net/Uri;");
    jobject uri = fUri ? env->GetStaticObjectField(mediaCls, fUri) : nullptr;
    env->DeleteLocalRef(mediaCls);
    if (!uri || OctoMusicJniExc(env, "EXTERNAL_CONTENT_URI")) { env->DeleteLocalRef(resCls); env->DeleteLocalRef(resolver); return false; }
    jclass strCls = env->FindClass("java/lang/String");
    if (!strCls || OctoMusicJniExc(env, "String FindClass")) { env->DeleteLocalRef(resCls); env->DeleteLocalRef(resolver); return false; }
    jobjectArray proj = env->NewObjectArray(3, strCls, nullptr);
    if (!proj || OctoMusicJniExc(env, "NewObjectArray proj")) { env->DeleteLocalRef(strCls); env->DeleteLocalRef(resCls); env->DeleteLocalRef(resolver); return false; }
    const char* cols[3] = {"_data", "relative_path", "display_name"};
    for (int i = 0; i < 3; i++)
    {
        jstring jc = env->NewStringUTF(cols[i]);
        env->SetObjectArrayElement(proj, i, jc);
        env->DeleteLocalRef(jc);
    }
    if (strCls) env->DeleteLocalRef(strCls);
    jobject cursor = env->CallObjectMethod(resolver, mQuery, uri, proj, nullptr, nullptr, nullptr);
    if (proj) env->DeleteLocalRef(proj);
    env->DeleteLocalRef(uri);
    env->DeleteLocalRef(resCls);
    env->DeleteLocalRef(resolver);
    if (!cursor || OctoMusicJniExc(env, "query call")) return false;
    jclass curCls = env->GetObjectClass(cursor);
    jmethodID mMove = env->GetMethodID(curCls, "moveToNext", "()Z");
    jmethodID mGetStr = env->GetMethodID(curCls, "getString", "(I)Ljava/lang/String;");
    jmethodID mGetCol = env->GetMethodID(curCls, "getColumnIndex", "(Ljava/lang/String;)I");
    jmethodID mClose = env->GetMethodID(curCls, "close", "()V");
    if (!mMove || !mGetStr || !mGetCol)
    {
        OctoMusicJniExc(env, "cursor methods");
        if (mClose) env->CallVoidMethod(cursor, mClose);
        if (curCls) env->DeleteLocalRef(curCls);
        env->DeleteLocalRef(cursor);
        return false;
    }
    auto colIndexOf = [&](const char* name) -> jint {
        jstring jn = env->NewStringUTF(name);
        jint idx = env->CallIntMethod(cursor, mGetCol, jn);
        env->DeleteLocalRef(jn);
        if (OctoMusicJniExc(env, "getColumnIndex")) return -1;
        return idx;
    };
    jint idxData = colIndexOf("_data");
    jint idxRel = colIndexOf("relative_path");
    jint idxDisp = colIndexOf("display_name");
    bool okc = (idxData >= 0 || (idxRel >= 0 && idxDisp >= 0));
    auto getColStr = [&](jint idx) -> std::string {
        if (idx < 0) return "";
        jstring js = (jstring)env->CallObjectMethod(cursor, mGetStr, idx);
        if (OctoMusicJniExc(env, "getString") || !js) return "";
        const char* p = env->GetStringUTFChars(js, nullptr);
        std::string v = p ? p : "";
        if (p) env->ReleaseStringUTFChars(js, p);
        env->DeleteLocalRef(js);
        return v;
    };
    if (okc)
    {
        while (env->CallBooleanMethod(cursor, mMove) == JNI_TRUE)
        {
            std::string fp = getColStr(idxData);
            if (fp.empty())
            {
                std::string rel = getColStr(idxRel);
                std::string disp = getColStr(idxDisp);
                if (!disp.empty()) fp = "/storage/emulated/0/" + rel + disp;
            }
            if (!fp.empty()) out.push_back(fp);
            if (out.size() >= 1000) break;
        }
    }
    if (mClose) env->CallVoidMethod(cursor, mClose);
    OctoMusicJniExc(env, "cursor close");
    if (curCls) env->DeleteLocalRef(curCls);
    env->DeleteLocalRef(cursor);
    LOGI("[Music] MediaStore query done ok=%d rows=%d", (int)okc, (int)out.size());
    return okc;
}
static void OctoMusicResolveListener()
{
    if (g_octoListenerTried) return;
    g_octoListenerTried = true;
    if (API::il2cpp_domain_get == nullptr) { g_octoListenerTried = false; return; }
    Il2CppDomain* dom = API::il2cpp_domain_get();
    if (!dom) { g_octoListenerTried = false; return; }
    Il2CppClass* kls = lib::il2cpp_find_class(dom, "UnityEngine", "AudioListener");
    if (!kls) { LOGE("[Music] AudioListener class not found"); return; }
    const MethodInfo* mi = OctoFindMethodByNameOnly(kls, "set_volume");
    if (!mi || !mi->methodPointer) { LOGE("[Music] AudioListener.set_volume not found"); return; }
    g_octoSetVolFn = (void (*)(float, const MethodInfo*))mi->methodPointer;
    g_octoSetVolMi = mi;
    LOGI("[Music] AudioListener.set_volume resolved");
}
static bool OctoMusicEnsurePlayer(JNIEnv* env, const std::string& path)
{
    static jclass cls = nullptr;
    static jmethodID mSetDS = nullptr, mLoop = nullptr, mPrep = nullptr, mReset = nullptr;
    if (!cls)
    {
        jclass c = env->FindClass("android/media/MediaPlayer");
        if (!c || OctoMusicJniExc(env, "FindClass")) return false;
        cls = (jclass)env->NewGlobalRef(c);
        env->DeleteLocalRef(c);
        jmethodID mInit = env->GetMethodID(cls, "<init>", "()V");
        mSetDS = env->GetMethodID(cls, "setDataSource", "(Ljava/lang/String;)V");
        mLoop = env->GetMethodID(cls, "setLooping", "(Z)V");
        mPrep = env->GetMethodID(cls, "prepare", "()V");
        g_mpMStart = env->GetMethodID(cls, "start", "()V");
        g_mpMPause = env->GetMethodID(cls, "pause", "()V");
        mReset = env->GetMethodID(cls, "reset", "()V");
        g_mpMIsPlaying = env->GetMethodID(cls, "isPlaying", "()Z");
        if (!mInit || !mSetDS || !mLoop || !mPrep || !g_mpMStart || !g_mpMPause || !mReset || !g_mpMIsPlaying)
        {
            OctoMusicJniExc(env, "GetMethodID");
            LOGE("[Music] MediaPlayer methods incomplete");
            return false;
        }
        jobject o = env->NewObject(cls, mInit);
        if (!o || OctoMusicJniExc(env, "NewObject")) return false;
        g_octoMpPlayer = env->NewGlobalRef(o);
        env->DeleteLocalRef(o);
        g_octoMpPrepared = false;
    }
    if (!g_octoMpPrepared || g_octoMpLoadedPath != path)
    {
        env->CallVoidMethod(g_octoMpPlayer, mReset);
        if (OctoMusicJniExc(env, "reset")) return false;
        jstring js = env->NewStringUTF(path.c_str());
        env->CallVoidMethod(g_octoMpPlayer, mSetDS, js);
        env->DeleteLocalRef(js);
        if (OctoMusicJniExc(env, "setDataSource")) { g_octoMpPrepared = false; return false; }
        env->CallVoidMethod(g_octoMpPlayer, mLoop, JNI_TRUE);
        if (OctoMusicJniExc(env, "setLooping")) { g_octoMpPrepared = false; return false; }
        env->CallVoidMethod(g_octoMpPlayer, mPrep);
        if (OctoMusicJniExc(env, "prepare")) { g_octoMpPrepared = false; return false; }
        g_octoMpLoadedPath = path;
        g_octoMpPrepared = true;
        LOGI("[Music] prepared track %s", path.c_str());
    }
    return true;
}
static void OctoMusicTick()
{
    OctoMusicLoadCfgOnce();
    bool enabled = Menu.Game.bMainMenuMusic;
    std::string scene;
    {
        std::lock_guard<std::mutex> lk(g_octoSceneMu);
        scene = g_octoSceneName;
    }
    bool inMenu = scene.empty() || scene.find("Menu") != std::string::npos;
    bool want = enabled && inMenu && !g_octoMusicPath.empty();
    OctoMusicResolveListener();
    if (want)
    {
        JNIEnv* env = OctoMusicEnv();
        if (env && OctoMusicEnsurePlayer(env, g_octoMusicPath))
        {
            jboolean playing = env->CallBooleanMethod(g_octoMpPlayer, g_mpMIsPlaying);
            if (!OctoMusicJniExc(env, "isPlaying") && !playing)
            {
                env->CallVoidMethod(g_octoMpPlayer, g_mpMStart);
                if (!OctoMusicJniExc(env, "start"))
                    LOGI("[Music] custom track playing (scene=%s)", scene.c_str());
            }
            if (!g_octoMpMuted && g_octoSetVolFn)
            {
                g_octoSetVolFn(0.0f, g_octoSetVolMi); // mute game audio: custom replaces default menu music
                g_octoMpMuted = true;
                LOGI("[Music] game listener muted");
            }
        }
    }
    else
    {
        if (g_octoMpPlayer)
        {
            JNIEnv* env = OctoMusicEnv();
            if (env && g_mpMIsPlaying && g_mpMPause)
            {
                jboolean playing = env->CallBooleanMethod(g_octoMpPlayer, g_mpMIsPlaying);
                if (!OctoMusicJniExc(env, "isPlaying") && playing)
                {
                    env->CallVoidMethod(g_octoMpPlayer, g_mpMPause);
                    OctoMusicJniExc(env, "pause");
                }
            }
        }
        if (g_octoMpMuted && g_octoSetVolFn)
        {
            g_octoSetVolFn(1.0f, g_octoSetVolMi);
            g_octoMpMuted = false;
            LOGI("[Music] game listener restored");
        }
    }
}

static void ThreadHookRegisterNatives()
{
    for (int i = 0; i < 120 && !s_RegNativesHooked.load(); i++)
    {
        JavaVM* vm = AcquireJavaVM();
        if (vm != nullptr)
        {
            JNIEnv* env = nullptr;
            jint gr = vm->GetEnv((void**)&env, JNI_VERSION_1_6);
            if (gr != JNI_OK || env == nullptr)
            {
                JavaVMAttachArgs args;
                args.version = JNI_VERSION_1_6;
                args.name = (char*)"audio-worker";
                args.group = nullptr;
                vm->AttachCurrentThread(&env, &args);
            }
            if (env != nullptr && HookRegisterNativesOnce(env))
                return;
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(500));
    }
    LOGE("[!] RegisterNatives hook: giving up after retries (touches will not work)");
}

// v6: race-free touch hook. The RegisterNatives intercept above can lose
// the race against Unity's own JNI_OnLoad registration. Instead, hook the
// impl directly: in this game's libunity.so the JNINativeMethod entry for
// "nativeInjectEvent" (Landroid/view/InputEvent;I)Z points to RVA 0x7B10CC
// (verified from the registration table + body disassembly). Poll maps for
// the libunity base and hook base+RVA; whichever path wins uses the mutex.
static uintptr_t FindModuleBase(const char* name)
{
    FILE* fp = fopen("/proc/self/maps", "r");
    if (fp == NULL)
        return 0;
    char line[1024];
    uintptr_t best = 0;
    while (fgets(line, sizeof(line), fp) != NULL)
    {
        if (strstr(line, name) == NULL)
            continue;
        uintptr_t start = (uintptr_t)strtoul(line, NULL, 16);
        if (start != 0 && (best == 0 || start < best))
            best = start;
    }
    fclose(fp);
    return best;
}

static void ThreadHookNativeInjectDirect()
{
    const uintptr_t kNativeInjectEventRVA = 0x7B10CC; // libunity.so 1.9.66
    for (int i = 0; i < 120 && !s_NativeInjectHooked.load(); i++)
    {
        uintptr_t base = FindModuleBase("libunity.so");
        if (base != 0)
        {
            void* target = (void*)(base + kNativeInjectEventRVA);
            std::lock_guard<std::mutex> guard(s_NativeInjectHookMutex);
            if (!s_NativeInjectHooked.load())
            {
                int rc = DobbyHook(target, (void*)_nativeInjectEvent, (void**)&nativeInjectEvent);
                LOGI("[+] nativeInjectEvent direct hook: base=%p target=%p rc=%d orig=%p",
                     (void*)base, target, rc, (void*)nativeInjectEvent);
                if (rc == 0 && nativeInjectEvent != nullptr)
                {
                    s_NativeInjectHooked = true;
                    return;
                }
            }
            else
                return; // RegisterNatives path won
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(500));
    }
    if (!s_NativeInjectHooked.load())
        LOGE("[!] nativeInjectEvent hook: giving up (touches will not work)");
}

extern "C"
JNIEXPORT jint JNICALL JNI_OnLoad(JavaVM* vm, void* reserved)
{
    JNIEnv* env;
    if (vm->GetEnv(reinterpret_cast<void**>(&env), JNI_VERSION_1_6) != JNI_OK)
        return JNI_ERR;

    HookRegisterNativesOnce(env); // patched

    return JNI_VERSION_1_6;
}

uintptr_t findLibrary(const char* libname, const char* perm, std::string& path)
{
    FILE* fp = fopen("/proc/self/maps", "r");
    if (fp == NULL)
        return 0x0;

    uintptr_t result = 0x0;

    char buff[1024] = {0};
    while (fgets(buff, sizeof(buff), fp) != NULL)
    {
        if (strstr(buff, libname) == NULL || strstr(buff, perm) == NULL)
            continue;

        result = (uintptr_t)strtoul(buff, NULL, 16);

        buff[strcspn(buff, "\n")] = '\0';

        path = strchr(buff, '/');
        break;
    }

    fclose(fp);
    return result != 0x0 ? result : findLibrary(libname, "rw-p", path);
}

static void ThreadLoad()
{
    LOGI("[+] ThreadLoad initialized.");

    LOGI("[+] Waiting for UI.");
    {
        void* addr;
        while ((addr = dlsym(RTLD_NEXT, "eglSwapBuffers")) == NULL)
            std::this_thread::sleep_for(std::chrono::seconds(1));

        DobbyHook(addr, (void*)_EglSwapBuffers, (void**)&EglSwapBuffers);
    }
}

__attribute__((constructor))
static void Initialize()
{
    if (!_RelChecksOk()) return; // [repack74] anti-crack gate
    LOGI("[+] Initialize library .");

    std::thread thread(ThreadLoad);
    thread.detach();

    // patched: catch Unity's RegisterNatives even when ART invokes
    // libunity's JNI_OnLoad instead of ours (we are loaded as a
    // libunity dependency, so Unity's registration happens after us).
    // v5: background retry thread (VM acquisition can fail in-ctor).
    {
        std::thread touchHook(ThreadHookRegisterNatives);
        touchHook.detach();
        std::thread touchDirect(ThreadHookNativeInjectDirect); // v6
        touchDirect.detach();
    }

    // patched: fallback il2cpp loader (maps watcher)
    std::thread watch(ThreadWatchIl2Cpp);
    watch.detach();
}

__attribute__((destructor))
static void Destroy()
{
    LOGI("[+] Destruct library.");
}

