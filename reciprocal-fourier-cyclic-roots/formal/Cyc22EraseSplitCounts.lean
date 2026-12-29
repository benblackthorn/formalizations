module

import Cyc22LiveMove
public import Cyc22EraseSplitNoPure

public section

/- Count repeated keys on the original input, not its reflected
   surrogate. All inequalities after mixed_small are prime uncertainty. -/
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Residue keys present in both parity layers. -/
@[expose] def paired := @Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.vacant
/-- Negation of a position index modulo eleven. -/
def reverseKey (t : Key) : Key := ⟨(11-t.val)%11,Nat.mod_lt _ (by decide)⟩

theorem reverse_twice : ∀ t : Key, reverseKey (reverseKey t) = t := by decide

theorem reverse_tag : ∀ (b : Bool) (t : Key), -tag b t = tag b (reverseKey t) := by
  decide

theorem paired_iff (V : Finset G) (i : Key) :
    i ∈ shared (freqZeros V) ↔ reverseKey i ∈ paired V := by
  simp [shared,paired,vacant,in_layer,in_freqZeros,reverse_tag]

/-- Reflection bijection from absent frequency-zero keys to paired support keys. -/
def reflectPair (V : Finset G) : ↥(shared (freqZeros V)) ≃ ↥(paired V) where
  toFun i := ⟨reverseKey i.val,(paired_iff V _).mp i.property⟩
  invFun t := ⟨reverseKey t.val,(paired_iff V _).mpr (by
    rw [reverse_twice]; exact t.property)⟩
  left_inv i := Subtype.ext (reverse_twice i.val)
  right_inv t := Subtype.ext (reverse_twice t.val)

theorem pair_card (V : Finset G) :
    (shared (freqZeros V)).card = (paired V).card := by
  have e := Fintype.card_congr (reflectPair V)
  rw [Fintype.card_coe,Fintype.card_coe] at e
  exact e

private theorem vacancy_budget {u n p l : ℕ} (h : u+n=11+p)
    (k : u<l) : 12+p≤n+l := by
  calc
    12+p = (11+p)+1 := by
      omega
    _ = (u+1)+n := by rw [← h]; simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    _ ≤ l+n := Nat.add_le_add_right (Nat.succ_le_of_lt k) n
    _ = n+l := Nat.add_comm _ _

theorem layer_limits (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0)
    (law : Law (primal q) x) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    ∀ b : Bool,
      12 + (paired Aᶜ).card ≤ V.card + (layer V b).card ∧
      12 + (paired V).card ≤ V.card + (layer Aᶜ b).card := by
  obtain ⟨mx,my⟩ := mixed_small (A := A) hq nx law size one two
  obtain ⟨oy,back⟩ := across_support (A := A) hq one two
  have h1 := partition A
  have h2 := partition (freqZeros V)
  have eqn : ((freqZeros V)ᶜ).card = V.card := by
    have e := Fintype.card_congr (reflectedComplement V)
    have gc : Fintype.card G = 22 := ZMod.card 22
    rw [Fintype.card_coe,Fintype.card_coe,Finset.card_compl,gc] at e
    rw [Finset.card_compl,gc,e]
    have bound := Finset.card_le_univ V
    rw [gc] at bound
    exact Nat.sub_sub_self bound
  have eqs := sizes (A := A) law one two
  change (vacant A).card + (Aᶜ).card = 11 + (paired Aᶜ).card at h1
  rw [eqn,pair_card] at h2
  intro b
  have t := vacancies_lt (A := A) hq one two b (mx b)
  have f := vacancies_lt (A := freqZeros V) hq oy back b (my b)
  rw [← eqs] at h1
  exact ⟨vacancy_budget h1 t,vacancy_budget h2 f⟩

private theorem total_repeat {n p a b : ℕ} (sum : n=a+b)
    (l : 12+p≤n+a) (r : 12+p≤n+b) : 24+2*p≤3*n := by
  calc
    _ = (12+p)+(12+p) := by
      rw [two_mul]
      change (12+12)+(p+p) = _
      simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    _ ≤ (n+a)+(n+b) := Nat.add_le_add l r
    _ = (n+n)+(a+b) := by omega
    _ = _ := by rw [← sum,show (3:ℕ)=2+1 by rfl,Nat.add_mul,one_mul,two_mul]

private theorem repeat_profiles :
    ∀ (n : Fin 11) (u v : Fin 4),
      24+2*u.val≤3*n.val → 24+2*v.val≤3*n.val →
      (n.val=8 ∧ u.val=0 ∧ v.val=0) ∨
      (n.val=9 ∧ u.val≤1 ∧ v.val≤1) ∨
      (n.val=10 ∧ u.val≤3 ∧ v.val≤3) := by decide

theorem small_profile (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0)
    (law : Law (primal q) x) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    (V.card = 8 ∧ (paired V).card = 0 ∧ (paired Aᶜ).card = 0) ∨
    (V.card = 9 ∧ (paired V).card ≤ 1 ∧ (paired Aᶜ).card ≤ 1) ∨
    (V.card = 10 ∧ (paired V).card ≤ 3 ∧ (paired Aᶜ).card ≤ 3) := by
  obtain ⟨v0,u0⟩ := layer_limits (A := A) hq nx law size one two false
  obtain ⟨v1,u1⟩ := layer_limits (A := A) hq nx law size one two true
  have sv := split_card V
  have sa := split_card Aᶜ
  have eqn := sizes (A := A) law one two
  rw [← eqn] at sa
  have U := total_repeat sa u0 u1
  have W := total_repeat sv v0 v1
  have bound {k : ℕ} (h : 24+2*k≤3*V.card) : k≤3 := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro hk
    have bad : 32≤30 :=
      ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 hk) 24).trans h).trans
        (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ size))
    exact (by decide : ¬(32:ℕ)≤30) bad
  exact repeat_profiles ⟨V.card,size⟩ ⟨(paired V).card,Nat.lt_succ_of_le (bound U)⟩
    ⟨(paired Aᶜ).card,Nat.lt_succ_of_le (bound W)⟩ U W

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
