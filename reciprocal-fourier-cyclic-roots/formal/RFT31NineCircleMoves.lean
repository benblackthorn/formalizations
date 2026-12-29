module

public import RFT31NineIteration

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

/-- Six slots per presentation. The first specialization is the low 24 bits.
Within a slot: time (5), phase (4), swap (1), reversals (1 each),
shifts (5 each), then two unused high bits. -/
abbrev slots (p : Fin 29) : ℕ :=
  match p.val with
  | 0 => 0x06da41200a810104811a3441010421200a21
  | 1 => 0x04ce8b03102b04ce2b03108b03104b04ce4b
  | 2 => 0x20204b1a1e4b1a1e8b20202b1a1e2b20208b
  | 3 => 0x031e41200081031ea12000e1031f01200021
  | 4 => 0x020a21020881020841020a41020a81020821
  | 5 => 0x0003010000810002410000e10002a1000021
  | 6 => 0x0037010608810036410608e10036a1060821
  | 7 => 0x02ca411814e102caa118142102cb01181481
  | 8 => 0x221c41031ee1221ca1031e21221d01031e81
  | 9 => 0x031e41200081031ea12000e1031f01200021
  | 10 => 0x06d8412008810106811a3641010621200821
  | 11 => 0x22dca11902e122dd0119022122dc41190281
  | 12 => 0x19004122de4122de8119002122de21190081
  | 13 => 0x22dea11900e122df0119002122de41190081
  | 14 => 0x001641001441001481001621001421001681
  | 15 => 0x270c2712c28712c247270c47270c8712c227
  | 16 => 0x1adc81000c411adc211ade21000e411ade81
  | 17 => 0x0006451ad4251ad6851ad4851ad625000445
  | 18 => 0x006e81260081006e210cd0411b3e41260021
  | 19 => 0x0cd4411b36212604811b3681260421006641
  | 20 => 0x006a810c0881006a2126d8411b3a410c0821
  | 21 => 0x1a66412608810136810cd841013621260821
  | 22 => 0x0c04812600810c04210cd04126d441260021
  | 23 => 0x1b3e2526dc25006e4526dc851b3e850c0c45
  | 24 => 0x1a62411b36210132811b3681013221006641
  | 25 => 0x000c811adc41000c21000e211ade41000e81
  | 26 => 0x000c811ade41000c21000e211adc41000e81
  | 27 => 0x0cd8211b3a41260841006a210cd881006a81
  | _ => 0x260c810c0881260c2126d8410cdc410c0821

/-- Circle move decoded from the entry for the chosen unit exponent. -/
abbrev move (p : Fin 29) (u : Fin 6) : Move :=
  let z := slots p / 16777216 ^ u.val
  { time := ((z % 32 : ℕ) : Time)
    phase := ((z / 32 % 16 : ℕ) : Phase)
    swap := z / 512 % 2 == 1
    reverse := fun b => z / (if b then 2048 else 1024) % 2 == 1
    shift := fun b => ((z / (if b then 131072 else 4096) % 32 : ℕ) : Time) }

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
