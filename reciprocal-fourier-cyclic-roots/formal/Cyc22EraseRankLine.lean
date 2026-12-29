module

public import Cyc22EraseMasks

public section

/- The kernel here belongs to the Live block A by V, not the
   complemented block B by Aᶜ. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical
open Submodule

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Restricted Fourier matrix viewed as a linear map on the live column set. -/
abbrev liveMap (q : ℂ) (k : ↥(roster q)) :=
  (subFourier q (A q k) k.val.2).mulVecLin

theorem live_nullity (q : ℂ) (k : ↥(roster q)) :
    Module.finrank ℂ (LinearMap.ker (liveMap q k)) = 1 := by
  obtain ⟨_,_,cv,rank⟩ := actual_masks q k
  have e := (liveMap q k).finrank_range_add_finrank_ker
  unfold liveMap at e
  rw [Matrix.finrank_range_mulVecLin] at e
  change (subFourier q (A q k) k.val.2).rank +
    Module.finrank ℂ (LinearMap.ker (liveMap q k)) =
    Module.finrank ℂ (↥(k.val.2) → ℂ) at e
  rw [rank,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,cv] at e
  exact Nat.add_left_cancel
    (show 10 + Module.finrank ℂ (LinearMap.ker (liveMap q k)) = 10 + 1 from e)

theorem live_kernel_line (q : ℂ) (k : ↥(roster q))
    (x v : ↥(k.val.2) → ℂ) (xn : x ≠ 0)
    (xk : x ∈ LinearMap.ker (liveMap q k))
    (vk : v ∈ LinearMap.ker (liveMap q k)) :
    ∃ c : ℂ, ∀ i, v i = c * x i := by
  have le : Submodule.span ℂ ({x} : Set (↥(k.val.2) → ℂ)) ≤
      LinearMap.ker (liveMap q k) := by
    apply Submodule.span_le.mpr
    intro y hy
    have e : y = x := hy
    rw [e]
    exact xk
  have eq : Submodule.span ℂ ({x} : Set (↥(k.val.2) → ℂ)) =
      LinearMap.ker (liveMap q k) := by
    apply Submodule.eq_of_le_of_finrank_eq le
    rw [live_nullity]
    apply finrank_span_singleton
    exact xn
  rw [← eq] at vk
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp vk
  exact ⟨c,fun i => (congrFun hc i).symm⟩

end Cyc22.LengthInterface.Erasure.Moving
end
