module

public import ConductorDescent.SmallNorm.TimeAlphabet

/-!
# The seventh-root inventories at order 11

The free phases are indexed by their offsets, with one more
value for phases outside the base. For each excluded inventory
a twelve-bit key gives the weight index and two distinct sites.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Seventh

universe u

variable {G : Type u} [CommGroup G] {t : Fin 11 ≃ G}

/-- Each vector is a weight packed into four-bit fields. -/
private def book : Fin 16 → ℕ :=
  ![(0x100000010010000000000000000000000000000000a00a000000 +
     0xa00000000000000000a00000000000000001000000000 * 2 ^ 240),
    (0x10000000000000000010000000000000000a00000000000000000a000000 +
     0xa00a00000000000000000000000000000001001000000 * 2 ^ 240),
    (0x10000100000010000000000000000000000a000000a0000 +
     0xa000000000000000000000000000a0100000000000000 * 2 ^ 240),
    (0x100000010000000000000000010000000000000000a00000000000000000 +
     0xa000000a00a0000000000000000000000000000000100 * 2 ^ 240),
    (0x100000000000000a000000000000100000000000000 +
     0xa0000000000000000000a000000a00000001000000100 * 2 ^ 240),
    (0xa00000000000000100000100000000000001 +
     0xa0000000000000a00000a000000000000001000000000 * 2 ^ 240),
    (0x100000010010000000000000000000000000000000a00 +
     0xa000000a00000000000000000a0000000000000000100 * 2 ^ 240),
    (0xa00000000000000100000100000000000001a0000000000000a00000 +
     0xa00000000000000100000000000000000000000000000 * 2 ^ 240),
    (0x10000000000000100000000010000000000a000000000 +
     0xa0000000000000a000000000000000000001000a00000 * 2 ^ 240),
    (0xa0000000000000010000000000000000000100000010000000a000000 +
     0xa0000000000000000000a000000000000001000000000 * 2 ^ 240),
    (0xa00000a0000000000000a10000000000000100000100000000000000 +
     0xa00000000000000000000000000000000010000000000 * 2 ^ 240),
    (0x200000020000100a000000a00000000000000000109 +
     0x100000000000090000a000000a00100 * 2 ^ 240),
    (0x400007000700004300007000000003400007000800004000008000700000 +
     0x300007000700003400000000700004400008000800004 * 2 ^ 240),
    (0x500000000000005600000000600006000006000500000500005000000005 +
     0x600000000000006000006000600000000005000500000 * 2 ^ 240),
    (0x700003000400007700003000000007700004000400007000004000300000 +
     0x700004000300007800000000400008800004000400008 * 2 ^ 240),
    (0x300007000800003400007000000004300008000700003000007000700000 +
     0x400008000700004400000000800004400007000700004 * 2 ^ 240)]

private theorem valid : ∀ i, BaseTest 11 (digit (book i)) := by
  unfold BaseTest CycleTest
  decide +kernel

/-- Seventh-root triple with indices 0, 1, 3 followed by a free triangle and pentagon. -/
@[expose]
def threeEight (x : Fin (35 + 1)) (y : Fin (21 + 1)) : Fin 11 → ℕ :=
  ![0, 15, 45, free x 0, free x 1, free x 2, free y 0, free y 1, free y 2, free y 3, free y 4]

/-- Complement of the seventh-root triple followed by a free seven-cycle. -/
@[expose]
def fourSeven (x : Fin (15 + 1)) : Fin 11 → ℕ :=
  ![30, 60, 75, 90, free x 0, free x 1, free x 2, free x 3, free x 4, free x 5, free x 6]

/-- Four punctured triangles followed by a free triangle. -/
@[expose]
def fourPairs (x : Fin (35 + 1)) : Fin 11 → ℕ :=
  ![65, 100, 95, 25, 5, 40, 20, 55, free x 0, free x 1, free x 2]

/-- Three punctured triangles followed by a free pentagon. -/
@[expose]
def threePairs (x : Fin (21 + 1)) : Fin 11 → ℕ :=
  ![35, 70, 50, 85, 80, 10, free x 0, free x 1, free x 2, free x 3, free x 4]

/-- Punctured pentagon at 1 and two punctured triangles, followed by a free triangle. -/
@[expose]
def longOne (x : Fin (35 + 1)) : Fin 11 → ℕ :=
  ![21, 42, 63, 84, 50, 85, 80, 10, free x 0, free x 1, free x 2]

/-- Punctured pentagon at exponent 15, two punctured triangles and a free triangle. -/
@[expose]
def longLeft (x : Fin (35 + 1)) : Fin 11 → ℕ :=
  ![35, 70, 36, 57, 78, 99, 80, 10, free x 0, free x 1, free x 2]

/-- Punctured pentagon at exponent 45, two punctured triangles and a free triangle. -/
@[expose]
def longRight (x : Fin (35 + 1)) : Fin 11 → ℕ :=
  ![35, 70, 50, 85, 66, 87, 3, 24, free x 0, free x 1, free x 2]

/-- Exceptional word with two punctured pentagons replacing the root at exponent 30. -/
@[expose]
def exceptionA : Fin 11 → ℕ :=
  ![60, 75, 90, 86, 2, 23, 44, 16, 37, 58, 79]

/-- Exceptional word with two punctured pentagons replacing the root at exponent 60. -/
@[expose]
def exceptionB : Fin 11 → ℕ :=
  ![30, 75, 90, 11, 32, 53, 74, 46, 67, 88, 4]

/-- Exceptional word with two punctured pentagons replacing the root at exponent 75. -/
@[expose]
def exceptionC : Fin 11 → ℕ :=
  ![30, 60, 90, 26, 47, 68, 89, 61, 82, 103, 19]

/-- Exceptional word with two punctured pentagons replacing the root at exponent 90. -/
@[expose]
def exceptionD : Fin 11 → ℕ :=
  ![30, 60, 75, 41, 62, 83, 104, 76, 97, 13, 34]

private def threeEightKey : Fin 36 → ℕ :=
  ![(0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x74507a * 2 ^ 240),
    (0x6807908a0692350860792355101340681342351340a70860972355100a7 +
     0x13407a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3340a70860971a81690a7 +
     0x33407a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a9960a70860971a81690a7 +
     0x45307a * 2 ^ 240),
    (0x510253486253043253154253043043253043043043154154253043043154 +
     0x43154 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x51007a * 2 ^ 240),
    (0x16819718a1690451865101a8045045645045045045379396197045045479 +
     0x4548a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3530a70860971a81690a7 +
     0x35307a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3340a70860971a81690a7 +
     0x33407a * 2 ^ 240),
    (0x2863542a86680354343543540350353540350350352a7286354035035354 +
     0x35354 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x73507a * 2 ^ 240),
    (0x3a8243386243045243153243045045243045045045153153243045045153 +
     0x45153 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x51007a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x51007a * 2 ^ 240),
    (0x2863432a8468053510143343053053343053053053143143343053053143 +
     0x53143 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x82007a * 2 ^ 240),
    (0x2863352a879a0344343353350340343350340340342a7286335034034335 +
     0x34335 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3430a70860971a81690a7 +
     0x34307a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a6450a70860971a81690a7 +
     0x43507a * 2 ^ 240),
    (0x3a8253386253253253134253397134253134253134134134253253368134 +
     0x134134 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0xa3407a * 2 ^ 240),
    (0x2863452a8668043435145345043043345043043043145145345043043145 +
     0x43145 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a9960a70860971a81690a7 +
     0x44507a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3340a70860971a81690a7 +
     0x33407a * 2 ^ 240),
    (0x4432547a9254043254143254043043254043043043143143254043043143 +
     0x43143 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x75307a * 2 ^ 240),
    (0x510243486243243243154243510154243154243154154154243243510154 +
     0x154154 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a6450a70860971a81690a7 +
     0x44307a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3350a70860971a81690a7 +
     0x33507a * 2 ^ 240),
    (0x6807908a0692340860792343971540681542341540a70860972343680a7 +
     0x15407a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x74507a * 2 ^ 240),
    (0x3a8253386253045253145253045045253045045045145145253045045145 +
     0x45145 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3430a70860971a81690a7 +
     0x34307a * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a3540a70860971a81690a7 +
     0x35407a * 2 ^ 240),
    (0x16819718a1690351864451a8035035635035035035379396197035035635 +
     0x35d01 * 2 ^ 240),
    (0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x51007a * 2 ^ 240)]

private theorem threeEight_check : ∀ (x : Fin (35 + 1)) (y : Fin (21 + 1)),
    (False) ∨
    witness heptad (threeEight x y) book ((threeEightKey x >>> (12 * y.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem threeEight_limit {x : Fin (35 + 1)} {y : Fin (21 + 1)}
    (sys : Equations heptad (threeEight x y) t) :
    False :=
  (threeEight_check x y).resolve_right (sys.no_witness valid)

private def fourSevenKey : ℕ :=
  0x513b01513513513000b01513513b01000513513513b01000

private theorem fourSeven_check : ∀ (x : Fin (15 + 1)),
    (x.val = 0 ∨ x.val = 5 ∨ x.val = 10) ∨
    witness heptad (fourSeven x) book ((fourSevenKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem fourSeven_limit {x : Fin (15 + 1)}
    (sys : Equations heptad (fourSeven x) t) :
    x.val = 0 ∨ x.val = 5 ∨ x.val = 10 :=
  (fourSeven_check x).resolve_right (sys.no_witness valid)

private def fourPairsKey : ℕ :=
  0x18948a3980890000a868a6a909a00008a3893a809ac020984a8389189000 +
     0xc0208a3a939809af241a938a4981a9e0409838949a098c02 * 2 ^ 240

private theorem fourPairs_check : ∀ (x : Fin (35 + 1)),
    (x.val = 0 ∨ x.val = 10 ∨ x.val = 15) ∨
    witness heptad (fourPairs x) book ((fourPairsKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem fourPairs_limit {x : Fin (35 + 1)}
    (sys : Equations heptad (fourPairs x) t) :
    x.val = 0 ∨ x.val = 10 ∨ x.val = 15 :=
  (fourPairs_check x).resolve_right (sys.no_witness valid)

private def threePairsKey : ℕ :=
  0x6807908a0691a70860791a81962a706827918a4970a70860971a81690a7 +
     0x80407a * 2 ^ 240

private theorem threePairs_check : ∀ (x : Fin (21 + 1)),
    (False) ∨
    witness heptad (threePairs x) book ((threePairsKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem threePairs_limit {x : Fin (21 + 1)}
    (sys : Equations heptad (threePairs x) t) :
    False :=
  (threePairs_check x).resolve_right (sys.no_witness valid)

private def longOneKey : ℕ :=
  0x18903003038a0301980300301a80303a90300304020301a9030030030030 +
     0x3068a03003019a0300300300301a903019803003019a030 * 2 ^ 240

private theorem longOne_check : ∀ (x : Fin (35 + 1)),
    (False) ∨
    witness heptad (longOne x) book ((longOneKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem longOne_limit {x : Fin (35 + 1)}
    (sys : Equations heptad (longOne x) t) :
    False :=
  (longOne_check x).resolve_right (sys.no_witness valid)

private def longLeftKey : ℕ :=
  0x2a81521520891520a815215209a15208a15215209a15209815215228a152 +
     0x15208a15215209a152289152152298152098152152098152 * 2 ^ 240

private theorem longLeft_check : ∀ (x : Fin (35 + 1)),
    (False) ∨
    witness heptad (longLeft x) book ((longLeftKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem longLeft_limit {x : Fin (35 + 1)}
    (sys : Equations heptad (longLeft x) t) :
    False :=
  (longLeft_check x).resolve_right (sys.no_witness valid)

private def longRightKey : ℕ :=
  0x2a804704738a0473980470472980473a90470471470472a8047047047047 +
     0x471470470472a80470470470472980472a904704739a047 * 2 ^ 240

private theorem longRight_check : ∀ (x : Fin (35 + 1)),
    (False) ∨
    witness heptad (longRight x) book ((longRightKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem longRight_limit {x : Fin (35 + 1)}
    (sys : Equations heptad (longRight x) t) :
    False :=
  (longRight_check x).resolve_right (sys.no_witness valid)

theorem exceptionA_excluded (sys : Equations heptad exceptionA t) : False := by
  apply sys.no_witness valid (key := 0x7a)
  unfold witness Separates
  decide +kernel

theorem exceptionB_excluded (sys : Equations heptad exceptionB t) : False := by
  apply sys.no_witness valid (key := 0x7a)
  unfold witness Separates
  decide +kernel

theorem exceptionC_excluded (sys : Equations heptad exceptionC t) : False := by
  apply sys.no_witness valid (key := 0x1a7)
  unfold witness Separates
  decide +kernel

theorem exceptionD_excluded (sys : Equations heptad exceptionD t) : False := by
  apply sys.no_witness valid (key := 0x446)
  unfold witness Separates
  decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Seventh
