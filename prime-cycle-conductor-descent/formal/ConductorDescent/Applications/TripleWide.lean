module

public import ConductorDescent.Applications.TripleBins
import ConductorDescent.Applications.TripleCommon

/-!
# One word must occupy at least four residues

Two triples of unequal steps would have opposite ternary
signatures. Two of equal step produce a height-two motion.
The two obstructions therefore leave at least one word of
width four or greater.
-/

public section

namespace ConductorDescent.Triples

variable {u v : ResidueWord}

private theorem pooled (h : LagTests u v) {d : ZMod 5} (hd : d ≠ 0) (t : CyclicTime 29) :
    transitions u t (bin d) + transitions v t (bin d) = 0 :=
  h.1 (fun x => if x = d then 1 else 0) (ite_eq_right hd.symm) t

theorem different_impossible (h : LiftTests u v) : ¬Different u v := by
  rintro ⟨k, c, e, hk, hu, hv, hf, hg⟩
  have hl := h.lags.affine k c e
  obtain ⟨ha, hb⟩ := extreme_edges hl hu hv
  obtain ⟨X, hx, hr, he⟩ := recorded hu (by decide) hf ((congruent h.1.1).affine hk c) ha
  obtain ⟨Y, hy, hs, hj⟩ := recorded hv (by decide) hg ((congruent h.1.2.1).affine hk e) hb
  apply separation (X := X) (Y := Y) hx hy hr hs
  intro z t
  cases z
  · rw [Bool.not_false, (he t).2.1, (hj t).1, mul_one]
    exact eq_neg_of_add_eq_zero_left (pooled hl (by decide : (2 : ZMod 5) ≠ 0) _)
  rw [Bool.not_true, (he t).1, (hj t).2.2, show -(2 * 2 : ZMod 5) = 1 by decide]
  exact eq_neg_of_add_eq_zero_left (pooled hl (by decide : (1 : ZMod 5) ≠ 0) _)

/-- At exact conductor 25 a pair of length 29 cannot have both low words of width at most
three. This conclusion does not require stabilization at higher powers. -/
theorem wide_member {A B : CyclicTime 29 → ℂ}
    (hp : (A, B) ∈ normalizedPairs 25 (CyclicTime 29)) (hc : rowConductor A = 25)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    (hu : IsResidueWord ξ A u) (hv : IsResidueWord ξ B v) :
    4 ≤ wordWidth u ∨ 4 ≤ wordWidth v := by
  by_contra! hw
  rcases dichotomy (u := u) (v := v) (by omega) (by omega) with h | h
  · have ht := h.wide hξ hp hc hu hv
    omega
  exact different_impossible (lift_tests hξ hp hu hv) h

end ConductorDescent.Triples
