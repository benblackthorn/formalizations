module

public import BHP12CoupledFive
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite

public section

/- All tuples here have the explicit DirectionLaw exponent. Words use
   one common list of physical units, first list entry applied last. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer
open Butson.SheetMeasure
open Butson.DirectionLaw.Exceptional.Words (Letter)
open Modes Modes.Quintic

local notation "Z" => (ZMod 5)
/-- Four residues specifying a coupled mode of the order-25 seed. -/
abbrev Address := Z × Z × Z × Z

/-- Physical mode function for the indicated four residue coordinates. -/
@[expose] def mode (p : Address) := atom (positive 5) p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Update a mode by one unit twist, leaving the first frequency invariant. -/
@[expose] def act (π : Family 5) (u : Zˣ) (p : Address) : Address :=
  (sendT π u p.1 p.2.1 p.2.2.2,sendL u p.2.1 p.2.2.1,p.2.2.1,
   sendD π u p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem on_mode (π : Family 5) (u : Zˣ) (p : Address) :
    (rectangle (Cyclo.twist (seed (positive 5) π) u)).mulVec (mode p) =
      mode (act π u p) :=
  on_atom (positive_primitive 5) π u p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The mode transformation for the untwisted seed. -/
@[expose] def turn (π : Family 5) := act π 1

theorem turn_rule (π : Family 5) (t l h d : Z) :
    turn π (t,l,h,d) =
      ((π l).symm (π l t-d),l-h,h,π (l-h) t-π (l-h) ((π l).symm (π l t-d))) := by
  have a : (1 : Zˣ).inv = 1 := rfl
  have b : (1 : Zˣ).val = 1 := rfl
  simp only [turn,act,sendD,sendL,sendT,a,b,one_mul]

/-- Compose the prescribed mode transformations with the rightmost letter acting first. -/
@[expose] def word (π : Family 5) : List Letter → Address → Address
  | [] => id
  | w :: ws => fun p => act π (physicalUnit w) (word π ws p)

/-- Set of nonnegative powers of the untwisted mode transformation. -/
@[expose] def powers (π : Family 5) := Set.range (fun n : ℕ => (turn π)^[n])
/-- Set of mode transformations produced by all finite twist words. -/
@[expose] def image (π : Family 5) := Set.range (word π)

/-- Number of distinct powers of the untwisted permutation. -/
@[expose] def cyclic (π : Family 5) := Nat.card ↥(powers π)
/-- Number of distinct transformations in the joint word image. -/
@[expose] def joint (π : Family 5) := Nat.card ↥(image π)

private theorem comm (f : Address → Address) (n : ℕ) (x : Address) :
    f (f^[n] x) = f^[n] (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem occurs (π : Family 5) (n : ℕ) : ∃ ws, word π ws = (turn π)^[n] := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨ws,e⟩ := ih
    refine ⟨⟨1,by decide⟩ :: ws,?_⟩
    funext p
    change act π (physicalUnit ⟨1, by decide⟩) (word π ws p) =
      (turn π)^[n] (turn π p)
    rw [physicalUnit_one]
    change turn π (word π ws p) = (turn π)^[n] (turn π p)
    rw [e]
    exact comm (turn π) n p

theorem included (π : Family 5) : powers π ⊆ image π := by
  rintro _ ⟨n,rfl⟩
  exact occurs π n

theorem sizes (π : Family 5) : 0 < cyclic π ∧ cyclic π ≤ joint π := by
  classical
  let f : Fin 1 → ↥(powers π) := fun _ => ⟨id,0,rfl⟩
  let g : ↥(powers π) → ↥(image π) := fun x => ⟨x.val,included π x.property⟩
  have h := Nat.card_le_card_of_injective f (fun _ _ _ => Subsingleton.elim _ _)
  rw [Nat.card_fin] at h
  refine ⟨h,Nat.card_le_card_of_injective g ?_⟩
  intro x y e
  exact Subtype.ext (congrArg (fun t : ↥(image π) => t.val) e)

/-- Family with the identity permutation in all five blocks. -/
@[expose] def plain : Family 5 := fun _ => Equiv.refl Z

private theorem plain_act (u : Zˣ) (t l h d : Z) :
    act plain u (t,l,h,d) = (t-u.inv*d,l-u.inv*h,h,d) := by
  change (t-u.inv*d,l-u.inv*h,h,u.val*(t-(t-u.inv*d))) = _
  rw [sub_sub_cancel,← mul_assoc,u.val_inv,one_mul]

private theorem plain_power (n : ℕ) (t l h d : Z) :
    (turn plain)^[n] (t,l,h,d) = (t-(n : Z)*d,l-(n : Z)*h,h,d) := by
  induction n generalizing t l with
  | zero => simp
  | succ n ih =>
    change (turn plain)^[n] (act plain 1 (t,l,h,d)) = _
    rw [plain_act,ih,Nat.cast_succ]
    have aux (x y : Z) : x-(1 : Zˣ).inv*y-(n : Z)*y = x-((n : Z)+1)*y := by
      have one : (1 : Zˣ).inv = 1 := rfl
      rw [one]
      ring
    simp only [aux]

private theorem plain_word (ws : List Letter) :
    ∃ n : ℕ, (turn plain)^[n] = word plain ws := by
  induction ws with
  | nil => exact ⟨0,rfl⟩
  | cons w ws ih =>
    obtain ⟨n,e⟩ := ih
    let u := physicalUnit w
    refine ⟨n+u.inv.val,?_⟩
    funext p
    obtain ⟨t,l,h,d⟩ := p
    change (turn plain)^[n+u.inv.val] (t,l,h,d) =
      act plain u (word plain ws (t,l,h,d))
    rw [← e,plain_power,plain_power,plain_act,Nat.cast_add,ZMod.natCast_zmod_val]
    have aux (x y : Z) : x-((n : Z)+u.inv)*y = x-(n : Z)*y-u.inv*y := by ring
    simp only [aux]

theorem fourier_zero : cyclic plain = joint plain := by
  have e : powers plain = image plain := by
    apply Set.ext
    intro f
    refine ⟨fun h => included plain h,?_⟩
    rintro ⟨ws,rfl⟩
    exact plain_word ws
  unfold cyclic joint
  rw [e]

end Butson.DirectionLaw.Optimizer
