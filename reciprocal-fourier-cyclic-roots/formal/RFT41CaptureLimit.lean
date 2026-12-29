module

public import RFT41CaptureRecover
import Mathlib.Topology.Algebra.Monoid

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Filter Topology Decone Loss Deletion Compactness Fibre Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Limiting readings with a separate formula at the distinguished coordinate. -/
noncomputable abbrev atLimit (v u : E) : P.J → ℂ :=
  Sum.elim (fun k => P.u k u / L P.j u) (fun i =>
    if i = d then lastSlot P d v (base d P.j) u else L P.j u / L i u)

variable {Λ : Type*} {l : Filter Λ} {e : Λ → ℂ} {z : Λ → E} {u : E}

omit [FiniteDimensional ℂ E] in
theorem last_tendsto (v : E) (h : Approach L (base d P.j) u l (weights P d ∘ e) z)
    (ho : ∀ i, i ≠ d → L i u ≠ 0) :
    Tendsto (fun a => lastSlot P d v (weights P d (e a)) (z a)) l
      (𝓝 (lastSlot P d v (base d P.j) u)) := by
  unfold lastSlot
  refine Tendsto.mul (Tendsto.neg ?_) (h.point (L P.j))
  refine tendsto_finsetSum (f := fun i a => weights P d (e a) i / L i (z a) * L i v)
    (a := fun i => base d P.j i / L i u * L i v) (Finset.univ.erase d) ?_
  intro i hi
  exact ((h.weight i).div (h.point (L i)) (ho i (Finset.mem_erase.mp hi).1)).mul
    tendsto_const_nhds

theorem converge [l.NeBot] (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    {v : E} (hv : L d v = 1) (hu : u ≠ 0)
    (h : Approach L (base d P.j) u l (weights P d ∘ e) z) :
    Tendsto (fun a => reading P d (e a) (z a)) l (𝓝 (atLimit P d v u)) := by
  have ho := survives hd hj hu h
  apply tendsto_pi_nhds.mpr
  rintro (k | i)
  · exact (h.point (P.u k)).div (h.point (L P.j)) (ho _ hj)
  · by_cases hi : i = d
    · subst i
      change Tendsto (fun a => reading P d (e a) (z a) (.inr d)) l
        (𝓝 (if d = d then lastSlot P d v (base d P.j) u else L P.j u / L d u))
      rw [ite_eq_left rfl]
      refine (last_tendsto P d v h ho).congr' ?_
      exact h.solution.mono fun _ ha => (recover P d hj hv ha).symm
    · change Tendsto (fun a => P.invs (rescale P d (e a) (P.readings (z a))) i) l
        (𝓝 (if i = d then lastSlot P d v (base d P.j) u else L P.j u / L i u))
      simp only [scale_old P d hi, ite_eq_right hi]
      exact (h.point (L P.j)).div (h.point (L i)) (ho i hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
