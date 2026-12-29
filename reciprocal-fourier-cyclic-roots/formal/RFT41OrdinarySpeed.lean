module

public import RFT41OrdinaryGrid

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

theorem slide_bound (d : ℕ) (x y : simplexQ.{u} d) (i : Fin (d + 1))
    (t u : unitInterval) {r a : ℝ}
    (hr : |coQ d x i - coQ d y i| ≤ r) (ha : |(t : ℝ) - (u : ℝ)| ≤ a) :
    |coQ d (slide d t x) i - coQ d (slide d u y) i| ≤ r + a := by
  let v := vertexQ.{u} d
  have ht : abs (1 - (t : ℝ)) ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact sub_le_self _ t.property.1
  have hv : |coQ d v i - coQ d y i| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [coQ_lo v i, coQ_hi y i],
      by linarith [coQ_lo y i, coQ_hi v i]⟩
  have he : coQ d (slide d t x) i - coQ d (slide d u y) i =
      (1 - (t : ℝ)) * (coQ d x i - coQ d y i) +
      ((t : ℝ) - (u : ℝ)) * (coQ d v i - coQ d y i) := by
    dsimp [v]
    rw [slide_co, slide_co]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hr
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ha

theorem sliding {D S : Type*} [TopologicalSpace D] [TopologicalSpace S]
    (s : unitInterval → D → D)
    (hs : Continuous (fun p : unitInterval × D => s p.1 p.2))
    (f : S → unitInterval) (g : S → D) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => s (f x) (g x)) :=
  hs.comp (hf.prodMk hg)

/-- Simplex map at the starting time of a subdivision interval. -/
noncomputable abbrev station (d k i : ℕ) : simplexQ.{u} d ⟶ simplexQ.{u} d :=
  TopCat.ofHom (⟨_, sliding (slide.{u} d) (slide_cont.{u} d)
    (fun _ => tick k i 0) (fun x => x) continuous_const continuous_id⟩ :
    ContinuousMap (simplexQ.{u} d) (simplexQ.{u} d))

/-- Simplex homotopy restricted to a subdivision interval. -/
noncomputable abbrev strip (d k i : ℕ) : cyl (simplexQ.{u} d) ⟶ simplexQ.{u} d :=
  TopCat.ofHom (⟨_, sliding (slide.{u} d) (slide_cont.{u} d)
    (tick k i ∘ Prod.fst) Prod.snd ((tick_cont k i).comp continuous_fst) continuous_snd⟩ :
    ContinuousMap (unitInterval × simplexQ.{u} d) (simplexQ.{u} d))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
