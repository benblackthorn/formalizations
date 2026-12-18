module

public import ConductorDescent.NineMotion.Middle.Transitions

/-!
# Accounting for unresolved intervals

An exception certifies just one integer. Check the key and
both endpoints at its position. Every unresolved bit must
come from one of these checked entries.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Search Lanes

/-- A record at which both endpoints are the specified integer. -/
@[expose] def single (z : Packet) (a : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  keyAt z e.1 = e.2.1 ∧ right z e.1 = e.2.2 ∧ cell width (lower z a) width e.1 = e.2.2

instance (z : Packet) (a : ℕ) (e : ℕ × ℕ × ℕ) : Decidable (single z a e) := by
  unfold single
  infer_instance

/-- Mark the listed rows whose keys and endpoints certify a singleton interval. -/
@[expose] def singles (z : Packet) (a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => (if single z a e then 1 <<< (e.1*width) else 0) ||| singles z a es

/-- The checked singletons contain every pending interval. -/
@[expose] def linked (z : Packet) (a : ℕ) : Prop :=
  link z ∧ (pending z a &&& singles z a (rest z)) = pending z a

instance (z : Packet) (a : ℕ) : Decidable (linked z a) := by unfold linked; infer_instance

/-- All realizable profiles for the key and step index have property P. -/
@[expose] def resolves (P : ℤ → Weights → Prop) (t u : ℕ) : Prop :=
  ∀ {m v}, Conditions m v → Normal v → key v = t → Represents v t u → P m v

/-- Each remaining key and coordinate word resolves the desired predicate. -/
@[expose] def answers (P : ℤ → Weights → Prop) (z : Packet) : Prop :=
  ∀ e ∈ rest z, resolves P e.2.1 e.2.2

variable {z : Packet} {a t u i j : ℕ} {P : ℤ → Weights → Prop}

private theorem listed {es : List (ℕ × ℕ × ℕ)}
    (he : (singles z a es).testBit (i*width) = true) :
    ∃ e ∈ es, e.1 = i ∧ single z a e := by
  induction es with
  | nil => simp [singles] at he
  | cons e es ih =>
    rw [singles,Nat.testBit_or,Bool.or_eq_true] at he
    rcases he with h|h
    · split at h
      · rename_i hh
        rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨e,.head _,Nat.eq_of_mul_eq_mul_right (by decide : 0 < width) h,hh⟩
      simp at h
    obtain ⟨f,hf,hi,hs⟩ := ih h
    exact ⟨f,List.mem_cons_of_mem e hf,hi,hs⟩

theorem resolves_in (h : linked z a) (ha : a < limit) (ok : answers P z)
    (hj : j < rows z) (hl : a ≤ u) (hr : u ≤ right z j) : resolves P (keyAt z j) u := by
  intro m v hm hn he hu
  obtain ⟨i,hi,hk,left',right'⟩ := reach h.1 hj hl hr
  rw [← hk] at he hu
  have bit := must_remain hm hn ha hi he hu left' right'
  have hq := congrArg (·.testBit (i*width)) h.2
  rw [Nat.testBit_and,bit,Bool.true_and] at hq
  obtain ⟨e,mem,hpos,hs⟩ := listed hq
  rw [single,hpos] at hs
  obtain ⟨key',u1,u2⟩ := hs
  have hp := lower_word (show 0 < rows z by omega) ha
  rw [← u1,read_full hp (left_lt z ha) hi] at u2
  have hh : u = e.2.2 := by omega
  refine ok e mem hm hn (he.trans key') ?_
  rwa [← key',← hh]

end ConductorDescent.NineMotion.Middle.Panel
