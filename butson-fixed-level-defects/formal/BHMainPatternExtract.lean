module

public import BHMainPatternShift

public section

noncomputable section

namespace BHMain.Pattern
open scoped BigOperators ComplexConjugate

theorem isolate (a : ℝ) (S : Finset ℝ) :
    a ∉ S → ∀ (c : ℂ) (w : ℝ → ℂ) (l r : ℝ), l < r →
    (∀ t : ℝ, l < t → t < r →
      c * tone a t + (∑ d ∈ S, w d * tone d t) = 0) → c = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ c w l r lt rel
    have h := rel ((l+r)/2) (by linarith) (by linarith)
    rw [Finset.sum_empty, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (tone_ne _ _)
  | @insert b S hb ih =>
    intro away c w l r lt rel
    have ne : a ≠ b := fun e => away (Finset.mem_insert.mpr (Or.inl e))
    have left : a ∉ S := fun h => away (Finset.mem_insert.mpr (Or.inr h))
    obtain ⟨u,hu,sep⟩ := distinguish ne (show 0 < (r-l)/4 by linarith)
    obtain ⟨ulo,uhi⟩ := abs_lt.mp hu
    have kill : c * (tone a u - tone b u) = 0 := by
      apply ih left (c * (tone a u - tone b u)) (fun d => w d * (tone d u - tone b u))
        (l + (r-l)/4) (r - (r-l)/4) (by linarith)
      intro t tl tr
      have g := rel t (by linarith) (by linarith)
      have f := rel (t+u) (by linarith) (by linarith)
      rw [Finset.sum_insert hb] at g f
      simp_rw [shift] at f
      have term (d : ℝ) :
          w d * (tone d u - tone b u) * tone d t =
          w d * (tone d t * tone d u) - w d * tone d t * tone b u := by ring
      simp_rw [term]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination f - (tone b u) * g
    exact (mul_eq_zero.mp kill).resolve_right (sub_ne_zero.mpr sep)

theorem extract_row (I : Type) [Fintype I] : ExtractRow I := by
  intro u v x y l r lt orth a
  let d (j : I) := x j - y j
  let A := Finset.univ.image d
  let c (b : ℝ) := ∑ j ∈ Finset.univ.filter (fun j => d j = b), u j * conj (v j)
  change c a = 0
  by_cases ha : a ∈ A
  · apply isolate a (A.erase a) (Finset.notMem_erase _ _) (c a) c l r lt
    intro t tl tr
    rw [Finset.add_sum_erase A (fun b => c b * tone b t) ha]
    calc
      _ = ∑ b ∈ A, ∑ j : I, if d j = b then (u j * conj (v j)) * tone b t else 0 := by
        simp only [c, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
      _ = ∑ j : I, perturbed (u j) (x j) t * conj (perturbed (v j) (y j) t) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        have hj : d j ∈ A := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        rw [ordered_phase]
        change _ = (u j * conj (v j)) * tone (d j) t
        simp [hj]
      _ = 0 := orth t tl tr
  · have no (j : I) : d j ≠ a := fun e => ha
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e⟩)
    simp [c, no]

theorem velocity_bound {I : Type} [Fintype I] (H : Matrix I I ℂ) :
    Module.finrank ℝ ↥(Submodule.span ℝ {X : Matrix I I ℝ | Straight H X}) ≤
      BHT11Amplify.rational H :=
  straight_bound (extract_row I) H

end BHMain.Pattern
