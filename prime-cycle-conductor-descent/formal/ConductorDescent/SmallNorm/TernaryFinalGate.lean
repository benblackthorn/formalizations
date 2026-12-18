module

public import ConductorDescent.SmallNorm.TernaryScreen

/-!
# Labels for the comparison of individual directions
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Multiplier used to locate the three fields in final comparison block 0. -/
@[expose]
def finalGate0Salt : ℕ :=
    0x446a340f633c9fa9edc17cbb2d70499c269f02f6ea0d7e9077e544b6845b +
    0x271a2df2236ddf6424fdfad80cb6be4882ea21162d5cc5eefcd92f3dacad * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000eb77b894c4 * 2 ^ 480

/-- Final comparison block 0, row A, with 2-bit fields at slots 0–698. -/
@[expose]
def finalGate0R0 : ℕ :=
    0x5538f4b9420940841238553749819a67004480980a084ec25f08e8105097 +
    0x78750e0d26ad963217d0b0d84f0000b1e3080c0218405b34b440a26003b4 * 2 ^ 240 +
    0x1c43622607b4b8f54c9804cc40814b500440b0c16080c6405e0045135354 * 2 ^ 480 +
    0x020716513018fcc0d0010f863aa6fc040f2000a44bf1c66822943c5ca011 * 2 ^ 720 +
    0x700d2ced000479f38d0c30a2c30ba4f000f4428b8c81c462060880616be1 * 2 ^ 960 +
    0x00000000000b0030c36a628c08484c68ed0317c086a42c452403d02a41d8 * 2 ^ 1200

/-- Final comparison block 0, row B, with 2-bit fields at slots 0–698. -/
@[expose]
def finalGate0R1 : ℕ :=
    0x416a5c000ff310414ad181003f0815160485420f61e40f83c8048f438093 +
    0x96f4c921102c2d415094018ae420201d744da306d06070b400c7e215b440 * 2 ^ 240 +
    0x1440158094c43372614000932077c448076801460c5c42a2483c2c34003d * 2 ^ 480 +
    0x445140114d411038e92441e005010590b4d20900000352bef9c0013800cc * 2 ^ 720 +
    0x235741100004800520328a878d38c00024d808403a362a210b00c843c305 * 2 ^ 960 +
    0x0000000000030a7d0ea402f304960020624310a0190007a92f04a012652a * 2 ^ 1200

/-- Final comparison block 0, row C, with 2-bit fields at slots 0–698. -/
@[expose]
def finalGate0R2 : ℕ :=
    0x614021640cd00290b859d4cc2f4b052f417382888541390467401792b132 +
    0x0021c214c07243e00800a1e0515810a61024490344c113208e22019c4f42 * 2 ^ 240 +
    0xd40cc8410a400a1d1010bc13a07088030812ee9395220e68000a83401630 * 2 ^ 480 +
    0x31f04c6d353012304a503023d81112c8849014a014021c4e702892503f1e * 2 ^ 720 +
    0xe30c2015212a230c27061780445a6e2b87ada3b1829005818cc250004c50 * 2 ^ 960 +
    0x0000000000044485340020a447c5482b9c1143440110800c7418d833d28e * 2 ^ 1200

/-- Final comparison block 0 combines one field from each of three rows of length 699. -/
@[expose]
def finalGate0 : Bucket :=
  ⟨finalGate0Salt, 699, finalGate0R0, finalGate0R1, finalGate0R2⟩

/-- Two-bit decision using all three comparison values. -/
@[expose]
def finalGate : Gate := ⟨fun _ => finalGate0⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
