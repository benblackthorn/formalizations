module

public import ConductorDescent.SmallNorm.MarkedBlocks

/-!
# The twelve parity tests

Each column is a residue vector packed in twelve bits. The two
coefficient tables add up both orientations against each of the
marks. For the seventh-root marks either complementary set gives
the same parity.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

/-- The twelve binary weights, by exponent. -/
@[expose]
def tests : ℕ :=
    0xc52a4f5078d53092e8bc91b59e48c7ae89b5b7475b2e93da14ac3a4a485f +
    0xc5d6c2d7c937788f73e9d8d90ebface45af11f09fc6403646bb6d5197e68 * 2 ^ 240 +
    0x5eb16cb5410e48fde1a8992b3d57e2ecbb568f756fe85f1bbd6e917e9002 * 2 ^ 480 +
    0x5f32635e50b22ebf87788146d93fd771a251033087e9ad4cb7a1779de273 * 2 ^ 720 +
    0x30918b08702243368f7d7d81099ae71b30c6c2cb004ebc2309f942c8b642 * 2 ^ 960 +
    0x869ccc8ea06c136 * 2 ^ 1200

/-- One coordinate of the binary weights. -/
@[expose]
def bitWeight (j : Fin 12) (i : ℕ) : ℕ :=
  if tests.testBit (12 * i + j.val) then 1 else 0

/-- The two lists of paired coefficients. -/
@[expose]
def columns (f : Bool) : ℕ :=
  if f then
    0x7080bb324ba00fcf14d98ae8c4a00572ab2c27148a82eaaf6dd770e2985f +
    0x923ce500b521db49e88a0569ce0721e0dfc5d6208efc6a3d05102479af86 * 2 ^ 240 +
    0x91ccdbbf4aff6945ce65e5fcbfa5f953abf6540998fc1bab5dd2a0470248 * 2 ^ 480 +
    0xc81ef10d10faa6638ca3877bb085ebb0cf26a145f9cd0ed574bf7cd6e337 * 2 ^ 720 +
    0xd888e21ede0cf1321c8abd0d659122c66e56d805a505a2e66efa85d2fc4 * 2 ^ 960 +
    0x2e4786f7d919bf1 * 2 ^ 1200
  else
    0x8ebc50a23b5c4a91d09ef019e3d7740b5ce053c2421b3678a29c1f879518 +
    0x7673f7055953e28ad9fdacd847bd475e0c9d39243667589108134c60995e * 2 ^ 240 +
    0x43057238ba0b101824c6167044b8ede9367963c3251b14ff543fd851cd45 * 2 ^ 480 +
    0x44a9a3ae475ecf611f9dec4a12ab30ff6376319f5a77623238a6fbf279ee * 2 ^ 720 +
    0x7d2f17569b11f9bca15f30c7c0285f0cf031c53f17c44f43f96625d186c5 * 2 ^ 960 +
    0x52fcacfc1b21a31 * 2 ^ 1200

/-- A letter outside the base has all coefficients zero. -/
@[expose]
def column (f : Bool) (i : ℕ) : ℕ := (columns f >>> (12 * i)) % 4096

/-- An individual bit of a column, for the parity check. -/
@[expose]
def bit (a j : ℕ) : ℕ := if a.testBit j then 1 else 0

/-- Recognition of the marked coefficient tables. -/
@[expose]
def Checks {d : ℕ} (D : Fin d → ℕ) (f : Bool) : Prop :=
  (∑ i, bitWeight 0 ((105 - D i) % 105)) % 2 = 1 ∧
  ∀ x : Fin 106, ∀ j : Fin 12,
    coefficient 2 D (bitWeight j) x.val = bit (column f x.val) j.val

theorem valid : ∀ j, BaseTest 2 (bitWeight j) := by
  unfold BaseTest CycleTest
  decide +kernel

theorem heptad_check : Checks heptad false := by
  unfold Checks
  decide +kernel

theorem rest_check : Checks rest false := by
  unfold Checks
  decide +kernel

theorem fifteen_check : Checks fifteen true := by
  unfold Checks
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten
