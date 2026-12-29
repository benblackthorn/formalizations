module

public import Cyc22ReversePencils
import Mathlib.Algebra.Polynomial.Roots

/-! Re-express the same two pencils in the unordered-hole coordinates. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

variable {M N : Finset F} {a b : ℕ} {r d : F}

/-- Inverse image of the residue subset under the chosen affine map. -/
@[expose] noncomputable def pulled (r d : F) (M : Finset F) : Finset F :=
  Finset.univ.filter fun x => r+d*x ∈ M

theorem mem_pulled {x : F} : x ∈ pulled r d M ↔ r+d*x ∈ M := by simp [pulled]

theorem chart_bijective (r : F) (hd : d ≠ 0) : Function.Bijective (fun x => r+d*x) := by
  refine ⟨fun _ _ h => mul_left_cancel₀ hd (add_left_cancel h),fun t => ?_⟩
  exact ⟨(t-r)/d, by dsimp only; rw [mul_comm d, div_mul_cancel₀ _ hd]; ring⟩

theorem restore (r : F) (M : Finset F) (hd : d ≠ 0) :
    (pulled r d M).image (fun x => r+d*x) = M := by
  ext t
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact mem_pulled.mp hx
  intro h
  obtain ⟨x,rfl⟩ := (chart_bijective r hd).2 t
  exact Finset.mem_image.mpr ⟨x,mem_pulled.mpr h,rfl⟩

theorem pulled_card (r : F) (M : Finset F) (hd : d ≠ 0) :
    (pulled r d M).card = M.card := by
  have h := congrArg Finset.card (restore r M hd)
  rw [Finset.card_image_of_injective _ (chart_bijective r hd).1] at h
  exact h

theorem pull_signed (r : F) (hd : d ≠ 0)
    (hb : b ≤ 11) (h : SignedPencil M N a b) : SignedPencil (pulled r d M) (pulled r d N) a b := by
  obtain ⟨A,B,hA,hB,hn,h₀,h₁⟩ := h
  let L : Polynomial F := C r + C d * X
  have hL : L.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (by simpa using (natDegree_C_mul_X_pow_le d 1))
  have he (x : F) : L.eval x = r+d*x := by simp [L]
  have hc (P : Polynomial F) : (P.comp L).natDegree ≤ P.natDegree :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hL).trans (by simp))
  refine ⟨A.comp L,B.comp L,(hc A).trans_lt hA,(hc B).trans_lt hB,?_,?_,?_⟩
  · intro hzero
    apply hn
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' B Finset.univ ?_ ?_
    · intro x _
      obtain ⟨t,rfl⟩ := (chart_bijective r hd).2 x
      have hz := congrArg (eval t) hzero
      rw [eval_comp, he, eval_zero] at hz
      exact hz
    · rw [Finset.card_univ, show Fintype.card F = 11 from ZMod.card 11]
      omega
  · intro x hx
    rw [eval_comp, eval_comp, he]
    exact h₀ _ (mem_pulled.mp hx)
  intro x hx
  rw [eval_comp, eval_comp, he]
  exact h₁ _ (mem_pulled.mp hx)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
