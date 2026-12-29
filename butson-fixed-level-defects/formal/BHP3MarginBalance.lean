module

public import BHP3MarginSurjection

public section

/- The left covectors are obtained by literal transpose symmetry,
not by replacing the ordinary transpose with the adjoint. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Gauss

theorem literal_symmetric (χ : Phase ℂ) (d : ℂ) (u : F) (a b : Site) :
    literal χ d u a b = literal χ d u b a := by
  have h : rect a b = rect b a := by unfold rect; ring1
  simp only [literal, Matrix.of_apply, h]

variable {A : Matrix Site Site ℂ} {E : Matrix Site Pack ℂ}
  {D : Matrix Pack Site ℂ} {μ : Pack → ℂ}

theorem fixed_margins (hs : ∀ a b, A a b = A b a)
    (hr : ∀ g : Axis → ℂ, A.mulVec (fun p => g p.1) = (fun p => g p.1))
    (hc : ∀ g : Axis → ℂ, A.mulVec (fun p => g p.2) = (fun p => g p.2)) :
    margins * A = margins := by
  have k (m : Marker) : A.mulVec (flag m) = flag m := by
    rcases m with (i|j)
    · exact hr (fun a => if a = i then 1 else 0)
    · exact hc (fun a => if a = j.val then 1 else 0)
  apply Matrix.ext
  intro m a
  change (∑ b : Site, flag m b * A b a) = flag m a
  refine Eq.trans ?_ (congrFun (k m) a)
  change _ = ∑ b : Site, A a b * flag m b
  apply Finset.sum_congr rfl
  intro b _
  rw [hs b a, mul_comm]

theorem margin_support (hm : margins * A = margins)
    (he : A * E = E * Matrix.diagonal μ)
    (oneSlot : ∀ i, μ i = 1 ↔ addressOf i = gauge) :
    ∀ m j, addressOf j ≠ gauge → (margins * E) m j = 0 := by
  have h : (margins * E) * Matrix.diagonal μ = margins * E := by
    rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, hm]
  intro m j hj
  have e := congrArg (fun M : Matrix Marker Pack ℂ => M m j) h
  change ((margins * E) * Matrix.diagonal μ) m j = (margins * E) m j at e
  rw [Matrix.mul_diagonal] at e
  have eq : (margins * E) m j * (μ j - 1) = 0 := by
    rw [mul_sub, e, mul_one, sub_self]
  exact (mul_eq_zero.mp eq).resolve_right
    (sub_ne_zero.mpr (fun k => hj ((oneSlot j).mp k)))

theorem margin_onto (he : E * D = 1) :
    Function.Surjective (margins * E).mulVec := by
  intro y
  refine ⟨D.mulVec (restore y),?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, he, Matrix.mul_one, all_margins]

end BHP3Rect.Spectrum.Listed
