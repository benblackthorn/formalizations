module

public import RFT21CapSpanInterface
public import RFT21IntervalInductionInterface
public import RFT41C14LiteralReadout

public section

/- Use the original positive Fourier forms as linear maps. Both
   shores retain their original ZMod 14 indices. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open Module
open scoped Classical

/-- Time and frequency marks of the length-fourteen graph. -/
abbrev Mark := ZMod 14 ⊕ ZMod 14
/-- Time mark of the zero residue. -/
abbrev origin : Mark := .inl 0
/-- Frequency mark of the trivial character. -/
abbrev tone : Mark := .inr 0

variable (q : ℂ)

/-- Labelled order-fourteen forms in the support argument. -/
abbrev L : Mark → Cap.Test (ZMod 14) := literal14 q

/-- Linear map taking all time and frequency readings together. -/
@[expose] def embed : (ZMod 14 → ℂ) →ₗ[ℂ] (Mark → ℂ) where
  toFun x i := L q i x
  map_add' x y := funext fun i => (L q i).map_add x y
  map_smul' c x := funext fun i => (L q i).map_smul c x

/-- Subspace of realizable joint readings at length fourteen. -/
@[expose] def V := LinearMap.range (embed q)

theorem member (x : ZMod 14 → ℂ) : embed q x ∈ V q := ⟨x,rfl⟩

theorem at_time (x : ZMod 14 → ℂ) (i : ZMod 14) :
    embed q x (.inl i) = x i := rfl

theorem at_frequency (x : ZMod 14 → ℂ) (j : ZMod 14) :
    embed q x (.inr j) = ∑ i : ZMod 14, q^(j.val*i.val) * x i := rfl

theorem pulse_at (i j : ZMod 14) :
    embed q (Cap.pulse (ZMod 14) i) (.inr j) = q^(j.val*i.val) := by
  rw [at_frequency]
  simp [Cap.pulse,mul_ite]

theorem top_rank :
    Cap.rowRank (L q) Finset.univ = Fintype.card (ZMod 14) := by
  have all : Cap.block (L q) Finset.univ = ⊤ := by
    apply top_unique
    intro f _
    rw [← Cap.reconstruction (ZMod 14) f]
    apply (Cap.block (L q) Finset.univ).sum_mem
    intro i _
    apply (Cap.block (L q) Finset.univ).smul_mem
    have m : L q (.inl i) ∈ Cap.block (L q) Finset.univ :=
      Submodule.subset_span ⟨.inl i,Finset.mem_univ _,rfl⟩
    have p : L q (.inl i) = Cap.time (ZMod 14) i := LinearMap.ext fun _ => rfl
    rwa [p] at m
  rw [Cap.rowRank,all,finrank_top,(Cap.coordinates (ZMod 14)).finrank_eq,Module.finrank_pi]

theorem on_span (J : Finset Mark) (x : ZMod 14 → ℂ)
    (h : ∀ i ∈ J, L q i x = 0) {f : Cap.Test (ZMod 14)}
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

end RF.T41.Fourteen.PhysicalLength.Nonresonant
