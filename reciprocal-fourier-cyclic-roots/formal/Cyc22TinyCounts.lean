module

public import Cyc22TinyPicks
public import Cyc22TinyAdjusted
public import Cyc22EraseSplitCounts

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
open scoped BigOperators Classical

open Cyc22Tiny11

/-- Membership pattern of a support in parity and residue coordinates. -/
@[expose] def marked (S : Finset G) : Layers :=
  fun b t => tag b (Picks.key t) ∈ S

theorem two_bits (S : Finset G) (t : Cyc22Tiny11.F) :
    twins (marked S) t ↔ Picks.key t ∈ paired S := by
  simp only [twins,marked,paired,vacant,Finset.mem_inter,in_layer]

theorem no_bits (S : Finset G) (t : Cyc22Tiny11.F) :
    missing (marked S) t ↔ Picks.key t ∈ paired (Sᶜ) := by
  simp only [missing,occurs,marked,paired,vacant,Finset.mem_inter,in_layer,Finset.mem_compl]
  exact ⟨fun h => ⟨fun h0 => h (Or.inl h0),fun h1 => h (Or.inr h1)⟩,
    fun h u => u.elim h.1 h.2⟩

theorem counts (A V : Finset G) (eq : V.card = (Aᶜ).card) (size : V.card < 11)
    (u : (paired V).card ≤ 3) (v : (paired (Aᶜ)).card ≤ 3)
    (down : (paired V).card ≤ (paired (Aᶜ)).card + (11 - V.card))
    (up : (paired (Aᶜ)).card ≤ (paired V).card + (11 - V.card)) :
    Picks (twins (marked V)) (twins (marked A)) ∧
    Picks (missing (marked A)) (missing (marked V)) := by
  have rows : (paired A).card + (Aᶜ).card = 11 + (paired (Aᶜ)).card := partition A
  have slots : (paired (Vᶜ)).card + V.card = 11 + (paired V).card := by
    have h : (paired (Vᶜ)).card + ((Vᶜ)ᶜ).card = 11 + (paired ((Vᶜ)ᶜ)).card :=
      partition (Vᶜ)
    simpa only [compl_compl] using h
  exact ⟨Picks.of_counts (two_bits V) (two_bits A) u
    (by linarith only [rows,eq,down,Nat.sub_add_cancel size.le]),
    Picks.of_counts (no_bits A) (no_bits V) v
      (by linarith only [slots,up,Nat.sub_add_cancel size.le])⟩

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Exactly the observed and omitted labelled keys in the nondisparate branch. -/
theorem picks_of_input (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0) (law : Law (primal q) x)
    (size : V.card < 11) (one : ExactSupport x V) (two : ExactSupport (wave q x) (Aᶜ))
    (held : ¬ ((paired V).card + (11 - V.card) < (paired (Aᶜ)).card ∨
               (paired (Aᶜ)).card + (11 - V.card) < (paired V).card)) :
    Picks (twins (marked V)) (twins (marked A)) ∧
    Picks (missing (marked A)) (missing (marked V)) := by
  have eq : V.card = (Aᶜ).card := sizes (A := A) law one two
  have small : (paired V).card ≤ 3 ∧ (paired (Aᶜ)).card ≤ 3 := by
    rcases small_profile (A := A) hq nx law size one two with
      ⟨_,h,k⟩ | ⟨_,h,k⟩ | ⟨_,h,k⟩
    all_goals constructor <;> linarith only [h,k]
  exact counts A V eq size small.1 small.2
    (le_of_not_gt fun h => held (Or.inr h)) (le_of_not_gt fun h => held (Or.inl h))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
end
