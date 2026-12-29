module

public import RFT31NineReaderDefinitions
public import RFT31NineParameters
public import RFT31NineScoreCheck

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- Two short byte tables. Their role is to provide a left inverse on the
displayed scores, not a classifier for arbitrary exponent words. -/
abbrev offsets : ℕ :=
  0x27001007001002080410000501051205020f1902090701000600000000030505 + 256 ^ 32 * (
    0x000701000a290030000911105b01081300200614011c000b0306120200000911 + 256 ^ 32 * (
    0x001005400006030200000a2f01001f))

/-- Packed byte table of roster labels. -/
abbrev labels : ℕ :=
  0x0f14280a1812000c0a31113106312723200d03310c0828222402231215063111 + 256 ^ 32 * (
    0x302103290e22000424030f01161e25150c252d05260c0d05170a210916142626 + 256 ^ 32 * (
    0x1122042c2a0c0a03292707121f2d06222608050e262621240d0f11220418071e + 256 ^ 32 * (
    0x22080017150308310200041514251c060909070d0f1710131a02162f2506040b + 256 ^ 32 * (
    0x232e10240d0e092721050e080a180b071d001123150f09191201100428161324 + 256 ^ 32 * (
    0x28101c0f25141b130e27021531270305310e24020d0a2110002728081a07190c + 256 ^ 32 * (
    0x203031050621313112312a1231102b23311131))))))

/-- Byte at a given position, counted from the least significant end. -/
abbrev octet (w j : ℕ) := w / 256 ^ j % 256

/-- Roster label obtained by offset and reduction of a score. -/
abbrev identify (d : ℕ) : ℕ :=
  octet labels ((d / 79 + octet offsets (d % 79)) % 211)

/-- Label read from the score of a representative in a chosen direction. -/
noncomputable abbrev reading (i : Index) (u : Fin 6) : ℕ :=
  identify (quick (key i) (direction u))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
