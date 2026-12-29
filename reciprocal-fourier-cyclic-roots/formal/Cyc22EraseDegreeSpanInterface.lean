module

public import RFT21CapCoordinateInterface
public import RFT21CapRankInterface
public import Cyc22LengthTerms
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Use the original positive Fourier forms as linear maps. Both
   shores retain their original G indices. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Module
open scoped BigOperators Classical

export RF.CyclicRootRoles.At22 (Mark)
/-- Time mark at zero used to fix the scale. -/
abbrev origin : Mark := .inl 0
/-- Frequency mark at zero. -/
abbrev tone : Mark := .inr 0

variable (q : ℂ)

/-- Linear functional taking the Fourier value at the selected frequency. -/
@[expose] def forward (j : G) : Cap.Test G where
  toFun x := wave q x j
  map_add' x y := by
    change (∑ i, coeff q j i * (x i + y i)) =
      (∑ i, coeff q j i * x i) + (∑ i, coeff q j i * y i)
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, coeff q j i * (c * x i)) = c * ∑ i, coeff q j i * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Family of time evaluations and Fourier linear functionals. -/
@[expose] def L : Mark → Cap.Test G := Sum.elim (Cap.time G) (forward q)

/-- Linear embedding by all time and Fourier evaluations. -/
@[expose] def embed : (G → ℂ) →ₗ[ℂ] (Mark → ℂ) where
  toFun x i := L q i x
  map_add' x y := funext fun i => (L q i).map_add x y
  map_smul' c x := funext fun i => (L q i).map_smul c x

/-- Image subspace of the arrangement evaluation map. -/
@[expose] def V := LinearMap.range (embed q)

theorem member (x : G → ℂ) : embed q x ∈ V q := ⟨x,rfl⟩

theorem at_frequency (x : G → ℂ) (j : G) :
    embed q x (.inr j) = ∑ i : G, coeff q j i * x i := rfl

theorem original (j i : G) :
    coeff q j i = q^(j.val*i.val) := rfl

theorem pulse_at (i j : G) :
    embed q (Cap.pulse G i) (.inr j) = coeff q j i := by
  rw [at_frequency]
  simp [Cap.pulse,mul_ite]

theorem top_rank :
    Cap.rowRank (L q) Finset.univ = Fintype.card G := by
  have all : Cap.block (L q) Finset.univ = ⊤ := by
    apply top_unique
    intro f _
    rw [← Cap.reconstruction G f]
    apply (Cap.block (L q) Finset.univ).sum_mem
    intro i _
    apply (Cap.block (L q) Finset.univ).smul_mem
    have m : L q (.inl i) ∈ Cap.block (L q) Finset.univ :=
      Submodule.subset_span ⟨.inl i,Finset.mem_univ _,rfl⟩
    have p : L q (.inl i) = Cap.time G i := LinearMap.ext fun _ => rfl
    rwa [p] at m
  rw [Cap.rowRank,all,finrank_top,(Cap.coordinates G).finrank_eq,Module.finrank_pi]

theorem on_span (J : Finset Mark) (x : G → ℂ)
    (h : ∀ i ∈ J, L q i x = 0) {f : Cap.Test G}
    (mem : f ∈ Cap.block (L q) J) : f x = 0 := by
  unfold Cap.block at mem
  refine Submodule.span_induction (p:=fun a _ => a x = 0) ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  · rfl
  · intro a b _ _ ha hb
    change a x + b x = 0
    rw [ha,hb,add_zero]
  · intro c a _ ha
    change c * a x = 0
    rw [ha,mul_zero]

end Cyc22.LengthInterface.Nonresonant
end
