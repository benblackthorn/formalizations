module

public import RFT21DeletionProjectInterface

public section

/- Bilinear duality, without complex conjugation or identifying V
   with a complement of its annihilator. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Minor
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Annihilator for the bilinear coordinate pairing. -/
@[expose] def dual (V : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {c | off V c}
  zero_mem' := by intro v; simp
  add_mem' := by
    intro a b ha hb v
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ha v,hb v,add_zero]
  smul_mem' := by
    intro t a ha v
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,ha v,mul_zero]

variable {V : Submodule ℂ (ι → ℂ)} {e : ι}

omit [DecidableEq ι] in
theorem pairs (u : V) (c : dual V) : (∑ i, u.val i * c.val i) = 0 := by
  calc
    _ = ∑ i, c.val i * u.val i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = 0 := (show off V c.val from c.property) u

theorem double (V : Submodule ℂ (ι → ℂ)) : dual (dual V) = V := by
  apply le_antisymm
  · intro x hx
    obtain ⟨b,hb⟩ := project V
    have same : x = ∑ j, x j • (b j).val := by
      funext i
      have h := pairs (V:=dual V) ⟨_,annihilator b hb i⟩ ⟨x,hx⟩
      simp only [remainder,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at h
      have left : (∑ j, spike j i * x j) = x i := by simp [spike,Cap.pulse,ite_mul]
      rw [left] at h
      let a : (ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
      change x i = a (∑ j, x j • (b j).val)
      rw [map_sum,h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [same]
    exact V.sum_mem fun j _ => V.smul_mem _ (b j).property
  · intro x hx
    exact fun c => pairs (⟨x,hx⟩ : V) c

theorem flip {R : Type*} [CommRing R] [Algebra ℂ R] {x d : ι → R}
    (h : LinearRows V x d) : LinearRows (dual V) d x := by
  constructor
  · intro c hc
    have m : c ∈ dual (dual V) := hc
    rw [double] at m
    exact h.right ⟨c,m⟩
  · intro v
    exact h.left v.val v.property

omit [Fintype ι] [DecidableEq ι] in
theorem normalize (hit : ∃ v : V, v.val e ≠ 0) :
    ∃ v : V, v.val e = 1 := by
  obtain ⟨v,h⟩ := hit
  exact ⟨(v.val e)⁻¹ • v,inv_mul_cancel₀ h⟩

theorem dual_normalize (miss : spike e ∉ V) :
    ∃ v : dual V, v.val e = 1 := by
  apply normalize
  by_contra no
  apply miss
  have hit : spike e ∈ dual (dual V) := by
    intro v
    have z : v.val e = 0 := Classical.byContradiction fun nz => no ⟨v,nz⟩
    simp [spike,Cap.pulse,ite_mul,z]
  rwa [double] at hit

end Deletion.Minor
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
