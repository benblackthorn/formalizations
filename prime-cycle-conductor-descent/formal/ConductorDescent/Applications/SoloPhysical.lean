module

public import ConductorDescent.Applications.SoloLinear
import ConductorDescent.Applications.RefinementRecovery

/-!
# Recovering a signed row

The free coordinates of the other class are signs. Use the
binary cube already checked for the two-row comparison and
restore the selected sites to their physical positions.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Recovered unknown signs for each choice of the free ones. -/
@[expose]
def candidate (M : ℕ → Bool) (k d i : ℕ) : Lanes :=
  let w := weightCard k 5
  let r := basis w (29 - k) 14 d (eqn M k) i
  total (fun j => times (broadcast w (2 ^ d) (get w j r)) (signs w d j)) d

/-- The complete physical word. -/
@[expose]
def phys (M : ℕ → Bool) (k d i : ℕ) : Lanes :=
  OddCatalog.small (fun j => if M j then broadcast (weightCard k 5) (2 ^ d) (zsign M k j)
    else candidate M k d (count (other M) j)) i

/-- The free-variable bound, checked for every selected subset. -/
@[expose]
def small (M : ℕ → Bool) (k d : ℕ) : ℕ :=
  let w := weightCard k 5
  Plane.anyBit (tally w (pivot w (29 - k) 14 (eqn M k)) (29 - k)) (d + 1)

variable {M : ℕ → Bool} {z : Word} {k p o d : ℕ}

private theorem at_candidate (hp : p < weightCard k 5) (ho : o < 2 ^ d) (i : ℕ) :
    coeff (weightCard k 5) p o (candidate M k d i) =
      score (weightCard k 5) p d (basis (weightCard k 5) (29 - k) 14 d (eqn M k) i)
        (fun j => coeff (weightCard k 5) p o (signs (weightCard k 5) d j)) := by
  rw [candidate, coeff, at_total, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

theorem Choice.recover (h : Choice M z k p) (hd : small M k d = DigitCheck.mask (weightCard k 5)) :
    ∃ q < weightCard k 5 * 2 ^ d, ∀ i < 29, (phys M k d i).atBit q = z i := by
  have hh : (small M k d).testBit p = true := hd.symm ▸ mask_bit h.bound
  obtain ⟨r, hr, he⟩ := Plane.anyBit_iff.mp hh
  have hf := ((tally_bit h.bound).mp he).le.trans (Nat.le_of_lt_succ hr)
  have hc : count (other M) 29 = 29 - k := by rw [count_other, h.length]
  obtain ⟨o, ho, ha⟩ := binary_parameters h.solve h.bound hf (fun j hj _ =>
    h.data.binary _ (site_lt (by rwa [hc])))
  refine ⟨_, field_bound h.bound ho, fun i hi => ?_⟩
  rw [phys, OddCatalog.small_eq]
  split
  · rename_i hm
    rw [← coeff, coeff_broadcast h.bound ho, h.at_sign hi, selectedSign, ite_eq_left hm]
  rename_i hm
  have hx : other M i = true := by simp [other, hm]
  have hl := index_lt hi hx
  rw [hc] at hl
  rw [← coeff, at_candidate h.bound ho, ha _ hl, freeSigns, pos_count hi hx]

end ConductorDescent.Solo
