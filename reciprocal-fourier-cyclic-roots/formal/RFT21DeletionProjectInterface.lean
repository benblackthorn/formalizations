module

public import RFT21DeletionGraphCarrier
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import RFT21DeletionSpikeCarrier

public section

/- Primal and opposite equations in the original coordinates. The
   only splitting is complex-linear, never over the parameter PID. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

private theorem rebuild (x : ι → ℂ) : (∑ j, x j • spike j) = x := by
  funext i
  let r : (ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  change r (∑ j, x j • spike j) = x i
  rw [map_sum]
  change (∑ j, x j * (if i = j then 1 else 0)) = x i
  simp [mul_ite]

theorem project (V : Submodule ℂ (ι → ℂ)) :
    ∃ b : ι → V, ∀ (v : V) (i : ι), (∑ j, (b j).val i * v.val j) = v.val i := by
  obtain ⟨U,hu⟩ := V.exists_isCompl
  let P := V.projectionOnto U hu
  refine ⟨fun j => P (spike j),?_⟩
  intro v i
  let r : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp V.subtype
  have id : P v.val = v := by
    unfold P
    rw [Submodule.projectionOnto_apply_left]
  have expand : (∑ j, v.val j • P (spike j)) = v := by
    have h := congrArg P (rebuild v.val)
    rw [map_sum,id] at h
    simpa only [map_smul] using h
  calc
    _ = ∑ j, r (v.val j • P (spike j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]; rfl
    _ = r v := by rw [← map_sum,expand]
    _ = _ := rfl

variable {V : Submodule ℂ (ι → ℂ)} {x d : ι → R}

/-- Coordinate of a unit vector minus the corresponding chosen vector. -/
@[expose] def remainder (b : ι → V) (i j : ι) : ℂ := spike j i - (b j).val i

theorem annihilator (b : ι → V)
    (hb : ∀ (v : V) (i : ι), (∑ j, (b j).val i * v.val j) = v.val i)
    (i : ι) : off V (remainder b i) := by
  intro v
  simp only [remainder,sub_mul,Finset.sum_sub_distrib,hb]
  simp [spike,Cap.pulse,ite_mul]

theorem projected (rows : LinearRows V x d)
    (P Q : R →ₗ[ℂ] R) : (∑ i, P (x i) * Q (d i)) = 0 := by
  obtain ⟨b,hb⟩ := project V
  have expand (i : ι) : x i = ∑ j, (b j).val i • x j := by
    have h := rows.left _ (annihilator b hb i)
    simp only [remainder,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] at h
    have delta : (∑ j, spike j i • x j) = x i := by
      rw [Finset.sum_eq_single_of_mem (f:=fun j => spike j i • x j)
        i (Finset.mem_univ _) (fun j _ hj => by simp [spike,Cap.pulse,Ne.symm hj])]
      simp [spike,Cap.pulse]
    exact delta.symm.trans h
  calc
    _ = ∑ i, (∑ j, (b j).val i • P (x j)) * Q (d i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [expand i,map_sum]
      simp only [map_smul]
    _ = ∑ j, P (x j) * Q (∑ i, (b j).val i • d i) := by
      simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc,mul_smul_comm]
    _ = 0 := by simp [rows.right]

/-- A linear dependence with nonzero coefficient at the distinguished index. -/
@[expose] def relation (e : ι) (f : ι → R) : Prop :=
  ∃ c : ι → ℂ, c e ≠ 0 ∧ (∑ j, c j • f j) = 0

theorem exceptional (rows : LinearRows V x d) (e : ι)
    (noncoloop : spike e ∉ V) (nonloop : ∃ v : V, v.val e ≠ 0) :
    relation e x ∧ relation e d := by
  obtain ⟨b,hb⟩ := project V
  obtain ⟨v,hv⟩ := nonloop
  have miss : ∃ i : ι, spike e i ≠ (b e).val i := by
    by_contra no
    have eq : spike e = (b e).val := by
      funext i
      exact Classical.byContradiction fun h => no ⟨i,h⟩
    exact noncoloop (eq.symm ▸ (b e).property)
  obtain ⟨i,hi⟩ := miss
  exact ⟨⟨remainder b i,sub_ne_zero.mpr hi,rows.left _ (annihilator b hb i)⟩,
    ⟨v.val,hv,rows.right v⟩⟩

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
