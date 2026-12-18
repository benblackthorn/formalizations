module

public import ConductorDescent.NineMotion.Middle.Maximum
public import ConductorDescent.NineMotion.Middle.Ordered
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Covering the initial keys

There are at most two choices at lag one and at most three
at each of the other thirteen lags. The word of zero skew coefficients is
handled separately.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan

open Lanes Finset

/-- A key shown impossible by at least one of the first tests. -/
@[expose] def removed (t : ℕ) : Prop := initial t ∧ ¬live t

/-- A digit equal to three away from lag one makes a key invalid. -/
@[expose] def invalid (n w z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => invalid n w z i ||| (lo n w z (i+1) &&& hi n w z (i+1))

/-- Flag keys with leading value one or two and all other skew digits ternary. -/
@[expose] def starter (n w z : ℕ) :=
  hi n w z 0 &&& (stripe n w ^^^ invalid n w z 13)

variable {n w r i : ℕ}

private theorem invalid_bit (hw : 32 ≤ w) (z : ℕ) (hr : r < n) (hs : i < 14) :
    (invalid n w z i).testBit (r*w) = false ↔
      ∀ a, 0 < a → a ≤ i → slope (item w z r) a ≠ 2 := by
  induction i with
  | zero => simp [invalid]
  | succ i ih =>
    rw [invalid,Nat.testBit_or,Bool.or_eq_false_iff,Nat.testBit_and,
      (sign_bits hw z hr hs).1,decide_eq_false_iff_not,ih (by omega)]
    constructor
    · rintro ⟨h,ht⟩ a ha he
      rcases he.eq_or_lt with rfl|hh
      · exact ht
      exact h a ha (Nat.le_of_lt_succ hh)
    intro h
    exact ⟨fun a ha hb => h a ha (by omega),h _ (by omega) le_rfl⟩

theorem starter_bit (hw : 32 ≤ w) (z : ℕ) (hr : r < n) :
    (starter n w z).testBit (r*w) = true ↔ initial (item w z r) := by
  have hz := slope_range (item w z r) 0
  rw [starter,Nat.testBit_and,Nat.testBit_xor,one (by omega) hr,Bool.true_xor,
    Bool.and_eq_true,Bool.not_eq_true',invalid_bit hw z hr (by decide),
    (sign_bits hw z hr (by decide : 0 < 14)).2.2.1,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hm⟩
    refine ⟨item_lt _ _ _,by omega,fun j hj he => ?_⟩
    have := hm j hj (by omega)
    have := slope_range (item w z r) j
    omega
  rintro ⟨_,he,hm⟩
  refine ⟨by omega,fun j hj hi => ?_⟩
  have := hm j hj (by omega)
  omega

private def digits (t : ℕ) : Bool × (Fin 13 → Fin 3) :=
  (decide (slope t 0 = 2),fun i => ⟨(slope t (i.val+1)+1).toNat%3,Nat.mod_lt _ (by decide)⟩)

private theorem unique {t s : ℕ} (ht : initial t) (hs : initial s)
    (he : digits t = digits s) : t = s := by
  refine key_inj ht.1 hs.1 fun i hi => ?_
  by_cases hz : i = 0
  · subst i
    have ha := congrArg Prod.fst he
    simp only [digits,decide_eq_decide] at ha
    have := ht.2.1
    have := hs.2.1
    omega
  have hu := ht.2.2 i (by omega) hi
  have hv := hs.2.2 i (by omega) hi
  have ha := congrArg (fun x => (x.2 ⟨i-1,by omega⟩).val) he
  simp only [digits, Nat.sub_add_cancel (show 1 ≤ i by omega)] at ha
  omega

theorem initial_bound (S : Finset ℕ) (h : ∀ t ∈ S, initial t) :
    S.card ≤ 3188646 := by
  have hh : Set.InjOn digits ↑S := fun {x} hx {y} hy he => unique (h x hx) (h y hy) he
  have hcard := card_le_univ (S.image digits)
  rw [card_image_iff.mpr hh,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin] at hcard
  exact hcard

end ConductorDescent.NineMotion.Middle.Scan
