module

public import ConductorDescent.SmallNorm.FibrePatterns
public import ConductorDescent.SmallNorm.FibreBases

/-!
# The multisets represented by the eighteen histograms

The first label is always the coset of unity. Entries from
complete triangles fill the three slots of one label equally.
The distinguished initial symbol occurs in the indicated multiset.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

/-- Symbols for one triangle. -/
@[expose]
def trio (i : ℕ) : Multiset ℕ := 3 * i ::ₘ (3 * i + 1) ::ₘ {3 * i + 2}

/-- The three triangles in the positive case. -/
@[expose]
def threeBag (i j k : ℕ) : Multiset ℕ := 0 ::ₘ (trio i + (trio j + trio k))

/-- One triangle and one collapsed pentagon after the punctured triangle. -/
@[expose]
def oneBag (i r : ℕ) : Multiset ℕ :=
  1 ::ₘ 2 ::ₘ (trio i + Multiset.replicate 5 r)

/-- Two triangles after the collapsed punctured pentagon. -/
@[expose]
def twoBag (i j : ℕ) : Multiset ℕ := Multiset.replicate 4 0 + (trio i + trio j)

/-- Possible symbol bags before the sites are ordered. -/
@[expose]
def shape : Fin 18 → Multiset ℕ := ![
  threeBag 0 0 0, threeBag 0 0 1, threeBag 0 1 1, threeBag 0 1 2,
  threeBag 1 1 1, threeBag 1 1 2, threeBag 1 2 3,
  oneBag 0 0, oneBag 0 1, oneBag 0 2, oneBag 1 0, oneBag 1 1, oneBag 1 2,
  oneBag 0 3, oneBag 1 3, oneBag 2 3, twoBag 1 1, twoBag 1 2]

theorem head_present (t : Fin 18) : (seed t).head ∈ shape t :=
  (by decide +kernel : ∀ t : Fin 18, (seed t).head ∈ shape t) t

theorem under (t : Fin 18) {i : ℕ} (hi : i ∈ shape t) : i < 3 * (seed t).groups :=
  (by decide +kernel : ∀ t : Fin 18, ∀ i ∈ shape t, i < 3 * (seed t).groups) t i hi

theorem histogram (t : Fin 18) :
    ((shape t).map (fun x => 16 ^ x)).sum = (seed t).counts :=
  (by decide +kernel : ∀ t : Fin 18,
    ((shape t).map (fun x => 16 ^ x)).sum = (seed t).counts) t

theorem small_one : twoBag 0 0 = shape 7 := by decide +kernel

theorem small_two : twoBag 0 1 = shape 10 := by decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
