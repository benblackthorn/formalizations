module

public import BHP12OrdinaryWords
public import BHP12TraceFrame

public section

/- A common synthesis matrix for every D-free family, at the same
   physical unit in each slot. The new slope uses the arriving key. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Modes Modes.Quintic
open Butson.DirectionLaw.Exceptional (Slot)
open Butson.DirectionLaw.Exceptional.PowerTrace (move)
local notation "Z" => (ZMod 5)
/-- Inverse of the twisted address permutation obtained by solving for the preceding site. -/
private def back (π : Family 5) (u : Zˣ) (p : Address) : Address :=
  let s := p.1
  let k := p.2.1
  let h := p.2.2.1
  let t := (π k).symm (u.inv*p.2.2.2+π k s)
  let l := k+u.inv*h
  (t,l,h,u.val*(π l t-π l s))

private theorem left (π : Family 5) (u : Zˣ) (p : Address) :
    back π u (act π u p) = p := by
  obtain ⟨t,l,h,d⟩ := p
  let s := sendT π u t l d
  let k := sendL u l h
  let z := u.val*(π k t-π k s)
  have a : (π k).symm (u.inv*z+π k s) = t := by
    dsimp only [z]
    rw [← mul_assoc,u.inv_val,one_mul,sub_add_cancel,Equiv.symm_apply_apply]
  have b : k+u.inv*h = l := sub_add_cancel _ _
  have c : u.val*(π l t-π l s) = d := by
    dsimp only [s,sendT]
    rw [Equiv.apply_symm_apply,sub_sub_cancel,← mul_assoc,u.val_inv,one_mul]
  change ((π k).symm (u.inv*z+π k s),k+u.inv*h,h,
    u.val*(π (k+u.inv*h) ((π k).symm (u.inv*z+π k s))-π (k+u.inv*h) s)) = (t,l,h,d)
  rw [a,b,c]

private theorem right (π : Family 5) (u : Zˣ) (p : Address) :
    act π u (back π u p) = p := by
  obtain ⟨s,k,h,d⟩ := p
  let t := (π k).symm (u.inv*d+π k s)
  let l := k+u.inv*h
  let z := u.val*(π l t-π l s)
  have a : sendT π u t l z = s := by
    dsimp only [sendT,z]
    rw [← mul_assoc,u.inv_val,one_mul,sub_sub_cancel,Equiv.symm_apply_apply]
  have b : sendL u l h = k := add_sub_cancel_right _ _
  have c : u.val*(π k t-π k s) = d := by
    dsimp only [t]
    rw [Equiv.apply_symm_apply,add_sub_cancel_right,← mul_assoc,u.val_inv,one_mul]
  change (sendT π u t l z,sendL u l h,h,
    u.val*(π (sendL u l h) t-π (sendL u l h) (sendT π u t l z))) = (s,k,h,d)
  rw [a,b,c]

/-- Permutation of the quintic mode labels induced by a single unit twist. -/
def action (π : Family 5) (u : Zˣ) : Equiv.Perm Slot where
  toFun := act π u
  invFun := back π u
  left_inv := left π u
  right_inv := right π u

theorem action_forward (π : Family 5) (u : Zˣ) :
    (action π u : Slot → Slot) = act π u := by rfl

theorem physical_action (π : Family 5) (u : Zˣ) :
    part π u = synth * move (action π u) * analyse := by
  have col (x : Cell 5) (z : Slot) :
      (part π u * synth) x z = synth x (action π u z) :=
    congrFun (on_mode π u z) x
  have middle : analyse * part π u * synth = move (action π u) := by
    rw [Matrix.mul_assoc]
    apply Matrix.ext
    intro i j
    trans (analyse * synth) i (action π u j)
    · change (∑ x : Cell 5, analyse i x * (part π u * synth) x j) =
        ∑ x : Cell 5, analyse i x * synth x (action π u j)
      simp only [col]
    · rw [analyse_synth,Matrix.one_apply]; rfl
  rw [← middle]
  trans (synth * analyse) * part π u * (synth * analyse)
  · rw [synth_analyse,Matrix.one_mul,Matrix.mul_one]
  · simp only [Matrix.mul_assoc]

end Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
