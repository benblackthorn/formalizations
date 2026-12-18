module

public import ConductorDescent.Applications.PentagonInventory
public import ConductorDescent.Applications.PentagonTurn
public import ConductorDescent.Applications.PentagonHalves

/-!
# The three stages of the time comparison

Compress a pair into eight columns, then fold it twice. At the
first stage the completed inventories and parity columns must
be compatible. At each finer stage the joint comparisons hold
again. The projected half-turn is used only when the alphabet
can be projected onto fifth roots.
-/

public section

namespace ConductorDescent.Pentagon

variable {q m : ℕ} [NeZero q] [NeZero m]

/-- Each time column has the prescribed number of entries. -/
@[expose]
def Sized (F : Frame q m) : Prop :=
  ∀ j, ∑ d, F j d = 24/m

/-- Single-row conditions at one resolution. -/
structure Fits (turn : Prop) (F : Frame q m) : Prop where
  size : Sized F
  half : turn → Turns F

/-- Necessary conditions on a pair of frames at one resolution. -/
structure Matches (turn : Prop) (F G : Frame q m) : Prop where
  left : Fits turn F
  right : Fits turn G
  linked : Linked F G

/-- Initial conditions on the physical inventories of an impure pair. -/
structure Starts (extra : Stock q → Stock q → Prop) (a b : Stock q) : Prop where
  left : Entire a
  right : Entire b
  impure : ¬ (Plain a ∧ Plain b)
  more : extra a b

/-- Initial conditions, expressed at parity resolution. -/
structure First (turn : Prop) (extra : Stock q → Stock q → Prop) (F G : Frame q 2) : Prop where
  initial : Starts extra (stock F) (stock G)
  matched : Matches turn F G

/-- An admissible pair of arrays at the next resolution. -/
structure Second (turn : Prop) (extra : Stock q → Stock q → Prop) (F G : Frame q 4) : Prop where
  first : First turn extra (parent F) (parent G)
  matched : Matches turn F G

/-- An admissible pair of arrays at the finest resolution. -/
structure Third (turn : Prop) (extra : Stock q → Stock q → Prop) (F G : Frame q 8) : Prop where
  second : Second turn extra (parent F) (parent G)
  matched : Matches turn F G

/-- No pair survives the three comparisons. -/
@[expose]
def Exclusion (turn : Prop) (extra : Stock q → Stock q → Prop) : Prop :=
  ∀ F G : Frame q 8, ¬ Third turn extra F G

variable {turn : Prop} {extra : Stock q → Stock q → Prop} {u v : Word q}

theorem Pooled.matches (hp : Pooled u v) (hm : m ∣ 24)
    (hh : turn → Turns (columns m u) ∧ Turns (columns m v)) :
    Matches turn (columns m u) (columns m v) :=
  ⟨⟨column_count hm u, fun h => (hh h).1⟩, ⟨column_count hm v, fun h => (hh h).2⟩,
    hp.linked hm⟩

theorem Pooled.third (hp : Pooled u v) (hu : Complete u) (hv : Complete v)
    (hi : ¬ (Pure u ∧ Pure v)) (he : extra (number u) (number v))
    (hh : ∀ n : ℕ, n ∣ 24 → turn → Turns (columns n u) ∧ Turns (columns n v)) :
    Third turn extra (columns 8 u) (columns 8 v) := by
  refine ⟨?_, hp.matches (by decide) (hh _ (by decide))⟩
  rw [parent_columns (m := 4) (by decide), parent_columns (m := 4) (by decide)]
  refine ⟨?_, hp.matches (by decide) (hh _ (by decide))⟩
  rw [parent_columns (m := 2) (by decide), parent_columns (m := 2) (by decide)]
  refine ⟨?_, hp.matches (by decide) (hh _ (by decide))⟩
  rw [inventory_columns, inventory_columns]
  exact ⟨hu, hv, by rwa [plain_iff, plain_iff], he⟩

/-- For a coprime multiplier use the projected half-turn. -/
theorem projected_criterion (hb : BaseBound) (hq : q.Coprime 5)
    (he : Exclusion (q := q) True (fun _ _ => True)) : Criterion q := by
  intro u v hu hv hp
  by_contra hn
  exact he _ _ (hp.third hu hv hn trivial (fun _ hm _ => hb.turns hq hm hu hv hp))

end ConductorDescent.Pentagon
