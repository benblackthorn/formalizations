module

public import ConductorDescent.Applications.ArcTone

/-!
# The twelve parity differences

Take ten differences between consecutive powers two steps
apart, followed by the differences at five and ten against zero.
Four places per signed residue suffice for this comparison.
A match exchanges the two packed keys.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Binary


/-- First argument in one difference. -/
@[expose]
def start (j : ℕ) : Digit 5 :=
  if j < 10 then 2^j else if j = 10 then 5 else 10

/-- The companion digit in the same pentagon. -/
@[expose]
def stop (j : ℕ) : Digit 5 :=
  if j < 10 then -(2^(j+2)) else 0

/-- A signed component of the key. -/
@[expose]
def sample (F : Row) (j : ℕ) := tone F (start j) - tone F (stop j)

/-- The least nonnegative residue modulo sixteen. -/
@[expose]
def residue (x : ℤ) := (x % 16).toNat

/-- Pack all twelve components, with either sign. -/
@[expose]
def key (F : Row) (b : Bool) :=
  pack 4 (fun j => residue (if b then -sample F j else sample F j)) 12

/-- Use the smaller of the two signed keys. -/
@[expose]
def lower (F : Row) := min (key F false) (key F true)

variable {F G : Row}

theorem congruent {j : ℕ} (hj : j < 12) : 5*start j = 5*stop j :=
  (by decide +kernel : ∀ i : Fin 12, 5*start i = 5*stop i) ⟨j,hj⟩

theorem key_link (hf : Good F) (hg : Good G) (h : Linked F G) (b : Bool) :
    key F b = key G (!b) := by
  apply pack_congr
  intro j hj
  have hs : sample F j = -sample G j := opposite hf hg h (congruent hj)
  cases b <;> simp [hs]

theorem lower_link (hf : Good F) (hg : Good G) (h : Linked F G) : lower F = lower G := by
  rw [lower, lower, key_link hf hg h false, key_link hf hg h true]
  exact min_comm _ _

theorem sample_shift (hf : Good F) (u t : Bool) {j : ℕ} (hj : j < 12) :
    sample (shift u t F) j = sample F j := by
  have hh := difference (good_shift u t hf) (congruent hj)
  have hv := difference hf (congruent hj)
  simp only [contrast, charge_shift] at hh hv
  unfold sample
  omega

theorem lower_shift (hf : Good F) (u t : Bool) : lower (shift u t F) = lower F := by
  have h (b : Bool) : key (shift u t F) b = key F b := by
    apply pack_congr
    intro j hj
    rw [sample_shift hf u t hj]
  rw [lower, h, h, lower]

end ConductorDescent.Pentagon.Parity
