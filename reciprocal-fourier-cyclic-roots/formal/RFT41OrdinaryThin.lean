module

public import RFT41OrdinaryMesh

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (d n k : ℕ) (r : ℝ)

theorem strip_thin (j : ℕ) (f : simplexQ.{u} n ⟶ simplexQ.{u} d)
    (hf : ThinQ d n r f) (g : simplexQ.{u} (n + 1) ⟶ cyl (simplexQ n)) :
    ThinQ d (n + 1) (r + widthQ k) (g ≫ cylMap f ≫ strip d k j) := by
  intro x y i
  exact slide_bound d (f (g x).2) (f (g y).2) i (tick k j (g x).1) (tick k j (g y).1)
    (hf (g x).2 (g y).2 i) (tick_thin k j _ _)

theorem sweep_thin (j : ℕ) (x : cq (simplexQ.{u} d) n) (hx : x ∈ meshQ d n r) :
    sweep (strip d k j) n x ∈ meshQ d (n + 1) (r + widthQ k) := by
  refine mesh_map d n r _ _ ?_ x hx
  intro f hf
  apply sweep_track
  intro g
  exact thin_atom d (n + 1) _ _ (strip_thin d n k r j f hf g)

theorem total_thin (x : cq (simplexQ.{u} d) n) (hx : x ∈ meshQ d n r) :
    completeQ d k n x ∈ meshQ d (n + 1) (r + widthQ k) := by
  suffices ∀ j, runPrism d k n j x ∈ meshQ d (n + 1) (r + widthQ k) from this (k + 1)
  intro j
  induction j with
  | zero => rw [run_begin]; exact Submodule.zero_mem _
  | succ j ih =>
    rw [run_step]
    exact Submodule.add_mem _ ih (sweep_thin d n k r j x hx)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
