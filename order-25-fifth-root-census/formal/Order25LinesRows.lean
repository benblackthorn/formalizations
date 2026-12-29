module

public import Order25LinesEntries
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod

/-! Recover the five-by-five row grid from the translates of a zero slice. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

variable {X : Expo} {T : Equiv.Perm Axis} {w : Axis → F}

theorem move_by (h : ∀ i j, X (T i) j = X i j + w j) (i : Axis) (d : F) :
    ∃ t : Axis, ∀ j, X t j = X i j + d * w j := by
  have hn (n : ℕ) : ∃ t : Axis, ∀ j, X t j = X i j + (n : F) * w j := by
    induction n with
    | zero => exact ⟨i,fun j => by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨T t,fun j => by rw [h t j,ht j,Nat.cast_succ]; ring⟩
  simpa only [ZMod.natCast_zmod_val] using hn d.val

/-- The zero slice has exactly five rows. Pairing each with the five
    residue increments gives a bijection, not a choice of orbit weights. -/
theorem row_grid (hx : Bands X) (h : ∀ i j, X (T i) j = X i j + w j)
    {o : Axis} (ho : w o ≠ 0) :
    ∃ R : Equiv.Perm Axis,
      (∀ s : F, X (R (s,0)) o = 0) ∧
      (∀ i : Axis, (R.symm i).2 = X i o * (w o)⁻¹) ∧
      ∀ s z j, X (R (s,z)) j = X (R (s,0)) j + z*w j := by
  classical
  let Z := {t : Axis // X t o = 0}
  let m := fun p : Z × F => Classical.choose (move_by h p.1.val p.2)
  have hm (p : Z × F) (j : Axis) : X (m p) j = X p.1.val j + p.2*w j :=
    Classical.choose_spec (move_by h p.1.val p.2) j
  have key (p : Z × F) : X (m p) o = p.2*w o := by
    rw [hm,p.1.property,zero_add]
  have hi : Function.Injective m := by
    intro p q he
    have hz : p.2 = q.2 := by
      apply mul_right_cancel₀ ho
      rw [← key p,← key q,he]
    refine Prod.ext (Subtype.ext (row_distinct hx ?_)) hz
    intro j
    have hs := congrArg (fun i => X i j) he
    change X (m p) j = X (m q) j at hs
    rw [hm,hm,hz] at hs
    exact add_right_cancel hs
  have hs : Function.Surjective m := by
    intro i
    let d := X i o * (w o)⁻¹
    obtain ⟨t,ht⟩ := move_by h i (-d)
    have hz : X t o = 0 := by
      rw [ht,neg_mul]
      have he : d*w o = X i o := by
        unfold d
        rw [mul_assoc,inv_mul_cancel₀ ho,mul_one]
      rw [he,add_neg_cancel]
    refine ⟨(⟨t,hz⟩,d),row_distinct hx ?_⟩
    intro j
    rw [hm]
    change X t j + d*w j = X i j
    rw [ht]
    ring
  let e := Equiv.ofBijective m ⟨hi,hs⟩
  have sz : Fintype.card Z * 5 = 25 := by
    have he := Fintype.card_congr e
    rw [Fintype.card_prod,axis_card] at he
    simpa only [F,ZMod.card] using he
  have sf : Fintype.card F = Fintype.card Z := by
    have h5 : Fintype.card F = 5 := ZMod.card 5
    omega
  let r : F ≃ Z := Fintype.equivOfCardEq sf
  let pair : Axis ≃ Z × F :=
    { toFun := fun i => (r i.1,i.2)
      invFun := fun p => (r.symm p.1,p.2)
      left_inv := fun i => by simp
      right_inv := fun p => by simp }
  let R := pair.trans e
  refine ⟨R,?_,?_,?_⟩
  · intro s
    change X (m (r s,0)) o = 0
    rw [key,zero_mul]
  · intro i
    obtain ⟨⟨s,z⟩,rfl⟩ := R.surjective i
    rw [R.symm_apply_apply]
    change z = X (m (r s,z)) o * (w o)⁻¹
    rw [key,mul_assoc,mul_inv_cancel₀ ho,mul_one]
  · intro s z j
    change X (m (r s,z)) j = X (m (r s,0)) j + z*w j
    simp only [hm,zero_mul,add_zero]

end LegendrePairs.Order25.Lines
