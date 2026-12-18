module

public import ConductorDescent.SmallNorm.TernaryScreen

/-!
# An index for each remaining reading
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Multiplier used to locate the three fields in catalogue index block 0. -/
@[expose]
def indexGate0Salt : ℕ :=
    0x4199ab458e67188bdb6a88305be7079d1139d189f1294a68deb20bab018b +
    0x10b6d18130eb5ad684b0c7cfde0ecfa49ca19f6dcd4d3f73937b2a8e85ba * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000e710f6c912 * 2 ^ 480

/-- Catalogue index block 0, row A, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate0R0 : ℕ :=
    0x4a073c88100ed64a3018e09929a624000000e64029f6ab715d66f580055a +
    0x0600309e6377c0037176ac071be76000b69375f1e700001fc00167001861 * 2 ^ 240 +
    0xf923000001e7243153fdec721e3f06f8b8191000fa6fbbbd868788004bb9 * 2 ^ 480 +
    0x0f500072d000dc17b4da79ced4001ec0008df924600006ac00563000a6b6 * 2 ^ 720 +
    0x0000000000000000000000000001548001a8df970788800a24002a080000 * 2 ^ 960

/-- Catalogue index block 0, row B, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate0R1 : ℕ :=
    0x000005c00000c030a1600000361e12e013aac7d1015265800000002be0d3 +
    0x64bb5ec0dbc3a0012c515000e47f680066e0005c707f3836370f0e136aa8 * 2 ^ 240 +
    0x000009b3fd8980b9a00033f800001d05fdb4e4541527425d78706b88da60 * 2 ^ 480 +
    0x800000000001ddaec68929ed7fea47400077800000904369c9c8918259c0 * 2 ^ 720 +
    0x00000000000000000000000007da24fde20f968002458006fa00389800cb * 2 ^ 960

/-- Catalogue index block 0, row C, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate0R2 : ℕ :=
    0x1f8e98fed980043274a7a5f400000000202000c011a46500056986303a04 +
    0x004c40077ca479bd13000231ba00024200042800000caa6adb99fd30e616 * 2 ^ 240 +
    0x1f98000000002e1138000000005548780009437f414000001260013f2c70 * 2 ^ 480 +
    0x9dc1a7800034002680000011bd16d5e62f2a00000047e94c00000000a330 * 2 ^ 720 +
    0x000000000000000000000000080aae902d6a7e7ea8b237c73e1e110eccec * 2 ^ 960

/-- Catalogue index block 0 combines one field from each of three rows of length 100. -/
@[expose]
def indexGate0 : Bucket :=
  ⟨indexGate0Salt, 100, indexGate0R0, indexGate0R1, indexGate0R2⟩

/-- Multiplier used to locate the three fields in catalogue index block 1. -/
@[expose]
def indexGate1Salt : ℕ :=
    0x14eb068999c96fa4d5bd5843877fd7daec9644500b6bea7f0cd98a838837 +
    0xbf631dfa7e975945eef3c1ee6c1ce23d5134751c73f24b50ce1a3e716023 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000521ad46614 * 2 ^ 480

/-- Catalogue index block 1, row A, with 11-bit fields at slots 0–97. -/
@[expose]
def indexGate1R0 : ℕ :=
    0xa213222a396f1d636ec9f52a0cb000000191d300196b728bc0013a180697 +
    0x429a000000b74000002c90005d4d537e09831b77180206b3f08432001d1e * 2 ^ 240 +
    0x03fb7953823c1f40013636b468cafebd269273ab71e769d60015100013ee * 2 ^ 480 +
    0xff7ad5ea92c070dc1000000000002c10005e3fb8fa4ae000385290000000 * 2 ^ 720 +
    0x00000000000000000000000000000023a800d2ea7320330203e34004ff35 * 2 ^ 960

/-- Catalogue index block 1, row B, with 11-bit fields at slots 0–97. -/
@[expose]
def indexGate1R1 : ℕ :=
    0xe9b5f000003b13a675c88aa37e6000000003bf3e20000078f844ec800364 +
    0x736f4003336e2c913f8000b4fe102e2d001168e048400136474581000001 * 2 ^ 240 +
    0x9d130ee000003fdf1291c0076c5d949c00000362001d9a31746420f595ed * 2 ^ 480 +
    0x64ded20000005d8000a748631a2d000fae000003251031b0007969da0030 * 2 ^ 720 +
    0x0000000000000000000000000000002762ae253c58c5413af230f900949b * 2 ^ 960

/-- Catalogue index block 1, row C, with 11-bit fields at slots 0–97. -/
@[expose]
def indexGate1R2 : ℕ :=
    0xa4800000000ee4d7b2889b4c0002d3f8f3db89000000bc6840003fc0c132 +
    0x0088cd3800ef20030c30d0004f1400008cc000003b2d1a000000009066a4 * 2 ^ 240 +
    0x0210a05267443380000000067f000b14f1d47000516a98fce4815c005480 * 2 ^ 480 +
    0x0000c3574000000d924200084ef2c523ec194007530010e4007808f882c0 * 2 ^ 720 +
    0x00000000000000000000000000000026c09d3a767c00232b92ba000000fc * 2 ^ 960

/-- Catalogue index block 1 combines one field from each of three rows of length 98. -/
@[expose]
def indexGate1 : Bucket :=
  ⟨indexGate1Salt, 98, indexGate1R0, indexGate1R1, indexGate1R2⟩

/-- Multiplier used to locate the three fields in catalogue index block 2. -/
@[expose]
def indexGate2Salt : ℕ :=
    0x33419e8be5eac2d253dc68e73d0babcaf13eec67369ddf9552b5868c0622 +
    0x959273b1bb184c33ec2cd2450d94d11deeaae1b3e67b93025a2c2dc04377 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000f37132ed7a * 2 ^ 480

/-- Catalogue index block 2, row A, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate2R0 : ℕ :=
    0xb8570a7cdb4005d2d3930a6b000a327cb6b74e000eab9d2ab000000007bb +
    0x865b1e43bdebcd642a99af3b46800251000ac75e8000018c22c2c8af3f62 * 2 ^ 240 +
    0x9c22b997c214c9f8bc000a8f42eb76c786000001454007772cebb04c2258 * 2 ^ 480 +
    0x152c00000a961abec92d61aa58000682222f00005ff705ac0012931f952a * 2 ^ 720 +
    0x00000000000000000000000000014464448807a000e680095a7115d0007a * 2 ^ 960

/-- Catalogue index block 2, row B, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate2R1 : ℕ :=
    0x7890b00192c001920000018cac6b7092a4a800d2ee1d1000000000159000 +
    0xbf16d1012017600282ae20de3180000053c41bed1c9000000005be000a88 * 2 ^ 240 +
    0x000000000093d2600000109cf386558c00000e00001fc41f48729dc6eeff * 2 ^ 480 +
    0x00005bc75da9227df000087c6411de00002d000290f55389d49bb0001e00 * 2 ^ 720 +
    0x00000000000000000000000007a80011e80000000239800d7a00271ef200 * 2 ^ 960

/-- Catalogue index block 2, row C, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate2R2 : ℕ :=
    0x000009a331f8174f123d9c001fd000ac2ee605b7a750000000916f070000 +
    0x0165684800a045ca27cf0770001aed37df8e77b15724e4c2c000a8052000 * 2 ^ 240 +
    0x03d1586001344c3528e2c4380004308c000173d6001ad0176e020c000390 * 2 ^ 480 +
    0x1ca80000095cf86ddb54172d12f1d67a1701a2bc833581f8007ae5a20180 * 2 ^ 720 +
    0x0000000000000000000000000394000005a900110412bda0011540002f00 * 2 ^ 960

/-- Catalogue index block 2 combines one field from each of three rows of length 100. -/
@[expose]
def indexGate2 : Bucket :=
  ⟨indexGate2Salt, 100, indexGate2R0, indexGate2R1, indexGate2R2⟩

/-- Multiplier used to locate the three fields in catalogue index block 3. -/
@[expose]
def indexGate3Salt : ℕ :=
    0xb890875e4bd94ab4bdc2858ea2e767390a405204c42c5fc7cb174ec9ab63 +
    0xda75b1a71d3ba9f1a03cbfae4696882e936e95e4e4a5f2868cfa4ad3d514 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000879ccb12fc * 2 ^ 480

/-- Catalogue index block 3, row A, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate3R0 : ℕ :=
    0x00462409f9800000e77e78004ef000770e897a49828c002c900000000453 +
    0x460015b8007c089c000af998d00fef4a202000c6800000afc61800faefec * 2 ^ 240 +
    0x03470002e1aa346000001318c74fe000edf30679ccc003a09be2eaea7194 * 2 ^ 480 +
    0x39ac0001b9d42b9b7787ee251f49011eec0030f8c57696bc00000c98cbc0 * 2 ^ 720 +
    0x0000000000000000000000000f038ee443cd8ca000001015c4000f6283d6 * 2 ^ 960

/-- Catalogue index block 3, row B, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate3R1 : ℕ :=
    0x15943000000b0800000000002be4e5734004901852736ec1333e3c845000 +
    0x426268f80086f1997100000013800624001a74d6000d3fc1d428002eefb8 * 2 ^ 240 +
    0x0506623e391f755b08741e20000011ade336915a002b10006fee07970005 * 2 ^ 480 +
    0x19900058600001000000646b3c0025b41c96415318001bc14800086d5640 * 2 ^ 720 +
    0x00000000000000000000000004265608609beb8001f2b849cb7b34c7a800 * 2 ^ 960

/-- Catalogue index block 3, row C, with 11-bit fields at slots 0–99. -/
@[expose]
def indexGate3R2 : ℕ :=
    0x7e3d177c0000069600127760000e0e3a2014340990e0000001022d8005b2 +
    0xe67c07134900000000000d93c9349536c3975a61fb5000000305f29ee0a3 * 2 ^ 240 +
    0x1800eec39912c4c18eda13700058cf8c960fa46a001540002b16de7d7c0b * 2 ^ 480 +
    0x07e800000000b1cb09ca336000002b6e3600063cb34e4d81390007ca9fbc * 2 ^ 720 +
    0x00000000000000000000000002a8deaf9ab84dbe00003f1e94e50000d400 * 2 ^ 960

/-- Catalogue index block 3 combines one field from each of three rows of length 100. -/
@[expose]
def indexGate3 : Bucket :=
  ⟨indexGate3Salt, 100, indexGate3R0, indexGate3R1, indexGate3R2⟩

/-- Multiplier used to locate the three fields in catalogue index block 4. -/
@[expose]
def indexGate4Salt : ℕ :=
    0x53076cee39e8d12fd27b202cc21c58543ea8994644920ff490f345004c6b +
    0x8055f84e2c16d09536eed9a3db9b41615f398a62906fc996a459d618828e * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000015e1375bfa2 * 2 ^ 480

/-- Catalogue index block 4, row A, with 11-bit fields at slots 0–106. -/
@[expose]
def indexGate4R0 : ℕ :=
    0x10ebf130de00051e90fbec00367000001b43e77fa6700028313b574003a0 +
    0xc81d2708a88f351be347a4457d8f25050017441004d9e6327ac800000af6 * 2 ^ 240 +
    0x07fa000003431e90002642e11e7489eaedcf10007f400200844f400044e2 * 2 ^ 480 +
    0x7c6400000de7fd82b8007f8586897d4ddd6c65f3da8b71cc007720012580 * 2 ^ 720 +
    0x000000651054be79ddd219000001bb3860e364bccb04800000f285a9c749 * 2 ^ 960

/-- Catalogue index block 4, row B, with 11-bit fields at slots 0–106. -/
@[expose]
def indexGate4R1 : ℕ :=
    0x566234c99a4003d74dcdfb8672200030a455453f60020c74530e2a4000dd +
    0x2c4a2ca939cdc7940018975cf71ac8008b2001d79428e13d0ed00062d0b4 * 2 ^ 240 +
    0x015e00000397e69165410007370260017e800000cfb81800732e51892b71 * 2 ^ 480 +
    0x57ef358b56d2226cdeb6000549fa80016c000000005f60002a80049bb000 * 2 ^ 720 +
    0x000000001900000005856e7ce922f078d0595fc76000000f78001d9000cd * 2 ^ 960

/-- Catalogue index block 4, row C, with 11-bit fields at slots 0–106. -/
@[expose]
def indexGate4R2 : ℕ :=
    0xd28000960000059417ccf0dcadc000c5c000000013c394d330012d85bd23 +
    0x01790000008a060724d1b3004d1e9cae00000000070a50b6bfb0000003d0 * 2 ^ 240 +
    0xa9e2000e5fc59dae4e3270f642001bfc75565000d08005e5000e4cf9f4d0 * 2 ^ 480 +
    0x00029180024049800664ec4000002570008580032100077d106c40ec0009 * 2 ^ 720 +
    0x0000000014c3e00000b84a000000ad0001dd7ab37a84000fe15dab19d000 * 2 ^ 960

/-- Catalogue index block 4 combines one field from each of three rows of length 107. -/
@[expose]
def indexGate4 : Bucket :=
  ⟨indexGate4Salt, 107, indexGate4R0, indexGate4R1, indexGate4R2⟩

/-- Multiplier used to locate the three fields in catalogue index block 5. -/
@[expose]
def indexGate5Salt : ℕ :=
    0x3469868b7a0da1b44af8df7c6ae5047ab9909b6f834e31527053f6032760 +
    0xd9651a0cf8aa388b15093b31409da3050e8ddc08889e714024e6553932c1 * 2 ^ 240 +
    0x0000000000000000000000000000000000000000000000000109eff8d8d4 * 2 ^ 480

/-- Catalogue index block 5, row A, with 11-bit fields at slots 0–94. -/
@[expose]
def indexGate5R0 : ℕ :=
    0x00332000659cc8ffebf782fb27314bd01580000008dd0b69d00017942000 +
    0x6037000381000aa800383bd6c23f7d2dd6ccc11d0b869e068000000d4000 * 2 ^ 240 +
    0xa53967400067800001eec4d0a5000113a20003348580066393741f612e87 * 2 ^ 480 +
    0xc7846eada12f91064993000f0ccc31bb7d6c08a0000e20012d800a8aad67 * 2 ^ 720 +
    0x00000000000000000000000000000000000000013c67d9092aacec08003b * 2 ^ 960

/-- Catalogue index block 5, row B, with 11-bit fields at slots 0–94. -/
@[expose]
def indexGate5R1 : ℕ :=
    0x3880071cf970799c9fc0019e000000000dde942d400134d83000a4245800 +
    0xae00011000724518003700ded828a000e8a48e5254a5cad3c00000000002 * 2 ^ 240 +
    0x03110b4de400000e5b3ffa70001fe00000000002744001f37800039154e9 * 2 ^ 480 +
    0xc3e5cb15c000003a10008ac58c000004ca55cac0001cce462332ec160031 * 2 ^ 720 +
    0x000000000000000000000000000000000000000003b91e3aba949cd3ed80 * 2 ^ 960

/-- Catalogue index block 5, row C, with 11-bit fields at slots 0–94. -/
@[expose]
def indexGate5R2 : ℕ :=
    0xb780000000067f484de06480c3760c6fc0072387e5b18a79659d09c59000 +
    0xfec458e04f001c777e000001f381fea2000e3c004835100f0ee0005066c2 * 2 ^ 240 +
    0x0000337be8b0800397cb22f125804535543abefdd780065f9f9050005ea2 * 2 ^ 480 +
    0x0001408001d7570003e20000ddef0007529bcbc8be95a000000000001c80 * 2 ^ 720 +
    0x0000000000000000000000000000000000000011a0001ca24e000070ac00 * 2 ^ 960

/-- Catalogue index block 5 combines one field from each of three rows of length 95. -/
@[expose]
def indexGate5 : Bucket :=
  ⟨indexGate5Salt, 95, indexGate5R0, indexGate5R1, indexGate5R2⟩

/-- Multiplier used to locate the three fields in catalogue index block 6. -/
@[expose]
def indexGate6Salt : ℕ :=
    0x4ff61b0a169d5f7a4fcfe3a487293dd6df90119eb1f6f4fdaded7076f419 +
    0xf9ecb7bdcb5eb37752642010da955ee2739e83f549cc79cfc679a003108b * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000001893a4072af * 2 ^ 480

/-- Catalogue index block 6, row A, with 11-bit fields at slots 0–93. -/
@[expose]
def indexGate6R0 : ℕ :=
    0x9e213654e1c00000001ea8002af000003edb266ed61fb387888fdf9a7eca +
    0x0158874a5e34a000f05550000028b487d33dd9325d813e25f828000013ac * 2 ^ 240 +
    0x0000f972cc001e10931380020024e0b814241552002dc4bf34ffb0000000 * 2 ^ 480 +
    0x875ad23407810d400000059a6400363434ba5a3eb22485a34b66f38b3800 * 2 ^ 720 +
    0x00000000000000000000000000000000000000000251d5c000001b5cd20f * 2 ^ 960

/-- Catalogue index block 6, row B, with 11-bit fields at slots 0–93. -/
@[expose]
def indexGate6R1 : ℕ :=
    0xbd00000170000000a9a000a87c9cf25c4ffd3e6d5917e58910000028074b +
    0x6b111fa5635ca207c2842ef106d528590003dc00000ed81c9bf800ab695c * 2 ^ 240 +
    0x1b994d800000000000000e1997000001068b959a0002b00000000306de8b * 2 ^ 480 +
    0xe48c0015400109ae60000000006d753f431d7e6c6ec785bc004279b40012 * 2 ^ 720 +
    0x000000000000000000000000000000000000000000137df000cc80000006 * 2 ^ 960

/-- Catalogue index block 6, row C, with 11-bit fields at slots 0–93. -/
@[expose]
def indexGate6R2 : ℕ :=
    0x07ab0573364002fce1d477ab31496a51aa843fb205066600033307c6b000 +
    0x0000299995536da8ba800001715e85b8ee94800056662f61c2a0086993a3 * 2 ^ 240 +
    0x1cc1000ee0007e7000001c2fe0b880014ace3001117a300044e000000000 * 2 ^ 480 +
    0x14fdeb000026215cb00000000291c54b61318a60000ec002d5800aa9013a * 2 ^ 720 +
    0x000000000000000000000000000000000000000000fb32d04bb523400000 * 2 ^ 960

/-- Catalogue index block 6 combines one field from each of three rows of length 94. -/
@[expose]
def indexGate6 : Bucket :=
  ⟨indexGate6Salt, 94, indexGate6R0, indexGate6R1, indexGate6R2⟩

/-- Block of the catalogue index table selected by an index from 0 to 6. -/
@[expose]
def indexGateBucket (i : ℕ) :=
  if i < 3 then
    if i < 1 then
      indexGate0
    else
      if i < 2 then
        indexGate1
      else
        indexGate2
  else
    if i < 5 then
      if i < 4 then
        indexGate3
      else
        indexGate4
    else
      if i < 6 then
        indexGate5
      else
        indexGate6

/-- Proposed eleven-bit catalogue index, checked against the complete reading. -/
@[expose]
def indexGate : Gate := ⟨fun x => indexGateBucket (x % 7)⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
