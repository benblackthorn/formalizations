module

import Cyc22Shared93Phase
public import Cyc22TinyCounts
public import Cyc22TinyDescent

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
open scoped BigOperators Classical

open Cyc22Tiny11

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Equivalence between the small field and the eleven layer keys. -/
@[expose] def keys : Cyc22Tiny11.F ≃ Key :=
  ⟨Picks.key,Picks.residue,Picks.residue_key,Picks.key_residue⟩

/-- Grid values read through the parity and residue encoding. -/
@[expose] def vector (x : G → ℂ) (b : Bool) (t : Cyc22Tiny11.F) : ℂ :=
  x (tag b (Picks.key t))

theorem vector_ne (nx : x ≠ 0) : vector x ≠ 0 := by
  intro dead
  apply nx
  funext i
  have hit : vector x (peel i).1 (Picks.residue (peel i).2) = 0 :=
    congrFun (congrFun dead (peel i).1) (Picks.residue (peel i).2)
  rw [vector,Picks.key_residue,tag_peel] at hit
  exact hit

open Cyc22.Shared93 renaming cyclic → period

theorem nontrivial_key (hq : IsPrimitiveRoot q 22) : q^12 ≠ 1 := by
  intro h
  exact (show ¬ ((22 : ℕ) ∣ 12) by decide) (hq.dvd_of_pow_eq_one 12 h)

private theorem on_key (hq : IsPrimitiveRoot q 22) (a t : Cyc22Tiny11.F) :
    ((q^12)^(Picks.key a).val)^(Picks.key t).val = Cyc22Tiny11.entry (q^12) a t := by
  have wrap : ∀ j k : Cyc22Tiny11.F,
      j.val*k.val = (j*k).val + 11*((j.val*k.val)/11) := by decide
  change ((q^12)^a.val)^t.val = (q^12)^(a*t).val
  rw [← pow_mul,wrap a t,pow_add,pow_mul,period hq,one_pow,mul_one]

theorem labelled (hq : IsPrimitiveRoot q 22) (b d : Bool) (a t : Cyc22Tiny11.F) :
    phase q (tag b (Picks.key a)) (tag d (Picks.key t)) =
      if b && d then -(Cyc22Tiny11.entry (q^12) a t) else Cyc22Tiny11.entry (q^12) a t := by
  rw [tag_phase hq,on_key hq]
  cases b <;> cases d <;> simp [digit]

theorem two_layers (f : G → ℂ) :
    (∑ t : Cyc22Tiny11.F, (f (tag false (Picks.key t)) + f (tag true (Picks.key t)))) =
      ∑ i : G, f i := by
  rw [Finset.sum_add_distrib,two_sums f]
  exact congrArg₂ (· + ·) (Equiv.sum_comp keys (fun j => f (tag false j)))
    (Equiv.sum_comp keys (fun j => f (tag true j)))

theorem signed_rows (hq : IsPrimitiveRoot q 22)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) (Aᶜ)) :
    (∀ b t, ¬ marked V b t → vector x b t = 0) ∧
    (∀ b a, marked A b a → (∑ t, Cyc22Tiny11.Orbit.piece (q^12) (vector x) b a t) = 0) := by
  have hx := present (A := A) one two
  refine ⟨fun b t h => hx.1 (tag b (Picks.key t)) h,?_⟩
  intro b a ha
  let f : G → ℂ := fun i => phase q (tag b (Picks.key a)) i * x i
  have van : (∑ i : G, f i) = 0 := hx.2 (tag b (Picks.key a)) ha
  refine Eq.trans ?_ ((two_layers f).trans van)
  refine Finset.sum_congr rfl fun t _ => ?_
  cases b <;> simp [Cyc22Tiny11.Orbit.piece,vector,f,labelled hq]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
end
