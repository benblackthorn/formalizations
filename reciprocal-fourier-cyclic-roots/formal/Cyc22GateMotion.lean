module

public import Cyc22GateLocal

public section

/- Same-root affine transport. The automorphism is explicit: translating
   the labels alone does not implement an arbitrary change of generator. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Gate

/-- Affine step with unit multiplier and cyclic translation. -/
abbrev Step := Gˣ × G

/-- Affine permutation of cyclic sites supplied by a step. -/
@[expose] def act (a : Step) : G ≃ G where
  toFun i := a.1.val * i + a.2
  invFun j := a.1.inv * (j - a.2)
  left_inv i := by simp only [add_sub_cancel_right, ← mul_assoc, a.1.inv_val, one_mul]
  right_inv j := by simp only [← mul_assoc, a.1.val_inv, one_mul, sub_add_cancel]

/-- Translation and dilation of a mask by the affine permutation. -/
@[expose] def move (a : Step) (A : Finset G) : Finset G :=
  Finset.univ.filter (fun i => (act a).symm i ∈ A)

theorem moved (a : Step) (A : Finset G) (i : G) :
    act a i ∈ move a A ↔ i ∈ A := by simp [move]

theorem move_card (a : Step) (A : Finset G) : (move a A).card = A.card := by
  let e : ↥A ≃ ↥(move a A) :=
    ⟨fun i => ⟨act a i.val,(moved a A i.val).mpr i.property⟩,
     fun j => ⟨(act a).symm j.val,(Finset.mem_filter.mp j.property).2⟩,
     fun i => Subtype.ext ((act a).symm_apply_apply i.val),
     fun j => Subtype.ext ((act a).apply_symm_apply j.val)⟩
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm

/-- Field automorphism matching one root to the product-slope power of the other. -/
@[expose] def Aligned (w z : ℂ) (a b : Step) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, σ w = z ^ (a.1 * b.1).val.val

variable {w z : ℂ} {a b : Step}

theorem swap_align (h : Aligned w z a b) : Aligned w z b a := by
  unfold Aligned
  rw [mul_comm b.1 a.1]
  exact h

theorem exp_residue (hz : IsPrimitiveRoot z 22) (n : ℕ) :
    z ^ (n : G).val = z ^ n := by
  rw [ZMod.val_natCast]
  calc
    _ = z ^ (n % 22 + 22 * (n / 22)) := by
      rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem dilate (hz : IsPrimitiveRoot z 22) (align : Aligned w z a b) :
    ∃ σ : ℂ ≃+* ℂ, ∀ i j, σ (coeff w i j) =
      coeff z (a.1.val * i) (b.1.val * j) := by
  obtain ⟨σ,e⟩ := align
  refine ⟨σ,?_⟩
  intro i j
  unfold coeff
  rw [map_pow,e,← pow_mul]
  refine (exp_residue hz _).symm.trans (Eq.trans ?_ (exp_residue hz _))
  apply congrArg (fun t : G => z ^ t.val)
  simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
  change (a.1.val * b.1.val) * (i*j) = (a.1.val*i)*(b.1.val*j)
  ring

/-- Row factor contributed by the column translation. -/
@[expose] def row (z : ℂ) (a b : Step) (i : G) := coeff z (act a i) b.2
/-- Column factor contributed by the row translation. -/
@[expose] def col (z : ℂ) (a b : Step) (j : G) := coeff z a.2 (b.1.val * j)

theorem coeff_ne (hz : IsPrimitiveRoot z 22) (i j : G) : coeff z i j ≠ 0 := by
  have h := Cycle.ker_merge (R := ℂ) hz i j (-i) j 0 0 (by ring)
  change coeff z i j * coeff z (-i) j = coeff z 0 0 at h
  intro e
  rw [e,zero_mul] at h
  simp [coeff] at h

theorem factors (hz : IsPrimitiveRoot z 22) (align : Aligned w z a b) :
    ∃ σ : ℂ ≃+* ℂ, ∀ i j, coeff z (act a i) (act b j) =
      row z a b i * σ (coeff w i j) * col z a b j := by
  obtain ⟨σ,e⟩ := dilate hz align
  refine ⟨σ,?_⟩
  intro i j
  have h₁ := Cycle.ker_merge (R := ℂ) hz (a.1.val*i) (b.1.val*j) a.2
    (b.1.val*j) (act a i) (b.1.val*j) (by change _ = (a.1.val*i+a.2)*(b.1.val*j); ring)
  have h₂ := Cycle.ker_merge (R := ℂ) hz (act a i) b.2 (act a i)
    (b.1.val*j) (act a i) (act b j) (by change _ = (act a i)*(b.1.val*j+b.2); ring)
  change coeff z (a.1.val*i) (b.1.val*j) * col z a b j =
    coeff z (act a i) (b.1.val*j) at h₁
  change row z a b i * coeff z (act a i) (b.1.val*j) = _ at h₂
  rw [e, mul_assoc, h₁]
  exact h₂.symm

end Cyc22.LengthInterface.Boundary.Gate
end
