module

public import ConductorDescent.SmallNorm.TenAlphabet
public import ConductorDescent.SmallNorm.TenTables
public import ConductorDescent.SmallNorm.ParityTables
public import ConductorDescent.SmallNorm.PentadOrders

/-!
# Checking a possible partition

First use the twelve parity tests and rule out a single exterior
site on either side of the companion. The weighted crossing score
then determines whether a lag comparison is needed. Only the first
row uses the convention that the second site on the first side is
one step from the first.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

/-- Five letters in the indicated side. -/
@[expose]
def side (W : Word) (r : Fin 126) (b : Bool) (i : Fin 5) : ℕ := W (slot r b i)

/-- Number of exterior occurrences on a side. -/
@[expose]
def outside (W : Word) (r : Fin 126) (b : Bool) : ℕ :=
  ∑ i, if 105 ≤ side W r b i then 1 else 0

/-- Addition of the twelve columns in characteristic two. -/
@[expose]
def checkSum (f : Bool) (W : Word) (r : Fin 126) : ℕ :=
  let c := fun i => column f (side W r true i)
  (c 0 ^^^ c 1 ^^^ c 2 ^^^ c 3 ^^^ c 4) % 4096

/-- Preliminary conditions for the companion. -/
@[expose]
def Admitted (f : Bool) (W : Word) (r : Fin 126) : Prop :=
  checkSum f W r = 0 ∧ outside W r true ≠ 1 ∧ outside W r false ≠ 1

/-- The base weight of one oriented pair. -/
@[expose]
def edge (i j : ℕ) : ℕ :=
  if i / 105 = j / 105 then weight ((i % 105 + 105 - j % 105) % 105) else 0

/-- Both orientations across the partition. -/
@[expose]
def crossingScore (W : Word) (r : Fin 126) : ℕ :=
  ∑ i, ∑ j, (edge (side W r true i) (side W r false j) +
    edge (side W r false j) (side W r true i))

/-- A shift and its square, evaluated on a single orbit. -/
@[expose]
def orbitScore (Y : Fin 5 → ℕ) (p : Fin 24) : ℕ :=
  let F := fun i => Y (order p i)
  ∑ i, (edge (F i) (F (i + 1)) + multiplier * edge (F i) (F (i + 2)))

/-- A shift and its square on both orbits. -/
@[expose]
def cost (W : Word) (r : Fin 126) (p q : Fin 24) : ℕ :=
  orbitScore (side W r true) p + orbitScore (side W r false) q

/-- Complement a score, including the indicated number of corrections. -/
@[expose]
def opposite (c v : ℕ) : ℕ := (modulus - (v + c * weight 0) % modulus) % modulus

/-- A lag class on which the first row may lie. -/
@[expose]
def present (j : Fin 12) (v : ℕ) : Bool := (lagTests j).get v == 0

/-- Class zero is reserved for the companion. -/
@[expose]
def LeftTest (W : Word) (r : Fin 126) : Prop :=
  let j := classes.get (crossingScore W r % modulus)
  j ≠ 0 ∧ ∀ i : Fin 12, j = i.val + 1 → ∀ p : Fin 6, ∀ q : Fin 24,
    present i (cost W r ⟨p.val, by omega⟩ q % modulus) = true

/-- The companion cannot meet any class above twelve. -/
@[expose]
def RightTest (W : Word) (r : Fin 126) : Prop :=
  let j := classes.get (opposite 10 (crossingScore W r))
  j ≤ 12 ∧ ∀ i : Fin 12, j = i.val + 1 → ∀ p q : Fin 24,
    present i (opposite (2 * (1 + multiplier)) (cost W r p q)) = false

theorem weighted : BaseTest modulus weight := by
  unfold BaseTest CycleTest
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten
