module

public import BHP12ModelWords

public section

/- Same ordered tuple on all letters. The source rescaling is c_l
   before a step and c_k at the arrival k=l-u.inv*h. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer
open Modes Modes.Quintic
local notation "Z" => (ZMod 5)
/-- Equivalence by a common input permutation, affine block map and separate affine output maps. -/
@[expose] def Related (π τ : Family 5) : Prop :=
  ∃ (σ : Equiv.Perm Z) (A : Zˣ) (B : Z) (c : Z → Zˣ) (b : Z → Z),
    ∀ k s, τ k s = (c k).val * π (A.val*k+B) (σ s) + b k

/-- Induced mode relabelling, rescaling the two frequencies with their respective block factors. -/
def relabel (σ : Equiv.Perm Z) (A : Zˣ) (B : Z) (c : Z → Zˣ) :
    Equiv.Perm Address where
  toFun p := (σ p.1,fibre A B p.2.1,A.val*p.2.2.1,(c p.2.1).inv*p.2.2.2)
  invFun p := (σ.symm p.1,(fibre A B).symm p.2.1,A.inv*p.2.2.1,
    (c ((fibre A B).symm p.2.1)).val*p.2.2.2)
  left_inv p := by
    obtain ⟨t,l,h,d⟩ := p
    change (σ.symm (σ t),(fibre A B).symm (fibre A B l),A.inv*(A.val*h),
      (c ((fibre A B).symm (fibre A B l))).val*((c l).inv*d)) = (t,l,h,d)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,← mul_assoc,A.inv_val,
      one_mul,← mul_assoc,(c l).val_inv,one_mul]
  right_inv p := by
    obtain ⟨t,l,h,d⟩ := p
    let j := (fibre A B).symm l
    change (σ (σ.symm t),fibre A B ((fibre A B).symm l),A.val*(A.inv*h),
      (c j).inv*((c j).val*d)) = (t,l,h,d)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,← mul_assoc,A.val_inv,
      one_mul,← mul_assoc,(c j).inv_val,one_mul]

theorem conjugate {π τ : Family 5} (e : Related π τ) :
    ∃ R : Equiv.Perm Address, ∀ (u : Zˣ) (z : Address),
      R (act τ u z) = act π u (R z) := by
  obtain ⟨σ,A,B,c,b,hπ⟩ := e
  have dist (j x y : Z) :
      π (fibre A B j) (σ x) - π (fibre A B j) (σ y) =
        (c j).inv * (τ j x - τ j y) := by
    have h : τ j x - τ j y = (c j).val *
        (π (fibre A B j) (σ x) - π (fibre A B j) (σ y)) := by
      change τ j x - τ j y = (c j).val *
        (π (A.val*j+B) (σ x) - π (A.val*j+B) (σ y))
      rw [hπ j x,hπ j y]
      ring
    rw [h,← mul_assoc,(c j).inv_val,one_mul]
  refine ⟨relabel σ A B c,?_⟩
  intro u z
  obtain ⟨t,l,h,d⟩ := z
  let s := sendT τ u t l d
  let k := sendL u l h
  have h0 : τ l t-τ l s = u.inv*d := by
    unfold s sendT
    rw [Equiv.apply_symm_apply,sub_sub_cancel]
  have hs : sendT π u (σ t) (fibre A B l) ((c l).inv*d) = σ s := by
    have h1 := dist l t s
    rw [h0,mul_left_comm (c l).inv u.inv d] at h1
    unfold sendT
    rw [← h1,sub_sub_cancel,Equiv.symm_apply_apply]
  have hk : sendL u (fibre A B l) (A.val*h) = fibre A B k := by
    change A.val*l+B-u.inv*(A.val*h) = A.val*(l-u.inv*h)+B
    ring
  change (σ s,fibre A B k,A.val*h,(c k).inv*(u.val*(τ k t-τ k s))) =
    (sendT π u (σ t) (fibre A B l) ((c l).inv*d),sendL u (fibre A B l) (A.val*h),
      A.val*h,u.val*(π (sendL u (fibre A B l) (A.val*h)) (σ t) -
        π (sendL u (fibre A B l) (A.val*h))
          (sendT π u (σ t) (fibre A B l) ((c l).inv*d))))
  rw [hs,hk,dist k t s,mul_left_comm (c k).inv u.val]

private theorem range_card {I : Type} (f g : I → Address → Address)
    (R : Equiv.Perm Address) (e : ∀ i z, R (f i z) = g i (R z)) :
    Nat.card ↥(Set.range f) = Nat.card ↥(Set.range g) := by
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨fun z => R (x.val (R.symm z)),by
        obtain ⟨i,hi⟩ := x.property
        refine ⟨i,?_⟩
        funext z
        rw [← hi,e,Equiv.apply_symm_apply]⟩
      invFun := fun x => ⟨fun z => R.symm (x.val (R z)),by
        obtain ⟨i,hi⟩ := x.property
        refine ⟨i,?_⟩
        funext z
        rw [← hi,← e,Equiv.symm_apply_apply]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    apply Subtype.ext
    funext z
    change R.symm (R (x.val (R.symm (R z)))) = x.val z
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro x
    apply Subtype.ext
    funext z
    change R (R.symm (x.val (R (R.symm z)))) = x.val z
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem same_sizes {π τ : Family 5} (e : Related π τ) :
    cyclic τ = cyclic π ∧ joint τ = joint π := by
  obtain ⟨R,hr⟩ := conjugate e
  constructor
  · apply range_card (fun n : ℕ => (turn τ)^[n]) (fun n : ℕ => (turn π)^[n]) R
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      change R ((turn τ)^[n] (act τ 1 z)) = (turn π)^[n] (act π 1 (R z))
      rw [ih,hr]
  · apply range_card (word τ) (word π) R
    intro ws
    induction ws with
    | nil => intro z; rfl
    | cons w ws ih =>
      intro z
      change R (act τ (physicalUnit w) (word τ ws z)) =
        act π (physicalUnit w) (word π ws (R z))
      rw [hr,ih]

end Butson.DirectionLaw.Optimizer
