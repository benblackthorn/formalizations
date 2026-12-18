module

public import ConductorDescent.Interval.PentadParity

/-!
# Soundness of the bisection test

Each nonidentity lag vector occurs on the restricted list. The
coordinatewise averages lie between the extremes of that list.
The charges bound the sum over the eight internal lags.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → Fin 5} {π : G →* Two}
  {out : Bool} {t : G} {cs : List Cover}

theorem member (n : Fintype.card G = 18) (rule : Rule A B)
    (valid : cs.all verified = true) (ht : t ∈ Even.lifts π (point out)) :
    columnRow A B t ∈ possible (pack π A) (pack π B) out cs := by
  obtain ⟨ne,pos⟩ := Even.mem_lifts.mp ht
  simp only [possible,List.mem_filter,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨rule.word n ne,cap_ok _ _ _ pos,fun c hc => ?_⟩
  exact price_total pos (List.all_eq_true.mp valid c hc) A B

private theorem bound (h : Halves π) (n : Fintype.card G = 18)
    {hs : List Row} (f : ∀ t ∈ Even.lifts π (point out), columnRow A B t ∈ hs) (i : Fin 5) :
    let m := if out then 9 else 8
    let z := total (pack π A) (pack π B) out
    (∃ r ∈ hs, m * r.get i ≤ z.get i) ∧ ∃ r ∈ hs, z.get i ≤ m * r.get i := by
  let S := Even.lifts π (point out)
  have pos : S.Nonempty := card_pos.mp (by rw [h.count]; cases out <;> decide)
  obtain ⟨v,hv,min⟩ := exists_min_image S (fun t => (columnRow A B t).get i) pos
  obtain ⟨w,hw,max⟩ := exists_max_image S (fun t => (columnRow A B t).get i) pos
  refine ⟨⟨_,f _ hv,?_⟩,_,f _ hw,?_⟩
  · rw [total_get n,← h.count,← smul_eq_mul,← sum_const]
    exact sum_le_sum min
  rw [total_get n,← h.count,← smul_eq_mul,← sum_const]
  exact sum_le_sum max

theorem plausible_of_mem (h : Halves π) (n : Fintype.card G = 18)
    {hs : List Row} (f : ∀ t ∈ Even.lifts π (point out), columnRow A B t ∈ hs) :
    plausible (total (pack π A) (pack π B) out) out hs = true := by
  have a := bound h n f 0
  have b := bound h n f 1
  have c := bound h n f 2
  have d := bound h n f 3
  have e := bound h n f 4
  simp only [plausible,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,a.1⟩,a.2⟩,b.1⟩,b.2⟩,c.1⟩,c.2⟩,d.1⟩,d.2⟩,e.1⟩,e.2⟩
  cases out
  · by_cases asym : ∃ r ∈ hs, r.symmetric = false
    · exact Or.inr asym
    have same (t) (ht : t ∈ Even.lifts π 1) : (columnRow A B t).symmetric = true := by
      exact Bool.eq_true_of_not_eq_false (fun u => asym ⟨_,f t ht,u⟩)
    exact Or.inl (Or.inr ⟨parity h n same 1,parity h n same 2⟩)
  exact Or.inl (Or.inl rfl)

theorem check_ok (h : Halves π) (n : Fintype.card G = 18)
    (rule : Rule A B) (valid : cs.all verified = true) :
    check (pack π A) (pack π B) cs = true := by
  rw [check,Bool.and_eq_true]
  exact ⟨plausible_of_mem h n (fun _ ht => member n rule valid ht),
    plausible_of_mem h n (fun _ ht => member n rule valid ht)⟩

theorem no_charge (h : Halves π) (n : Fintype.card G = 18) (rule : Rule A B) (c : Charge) :
    c.rulesOut (pack π A) (pack π B) = false := by
  by_contra! bad
  have contradiction := Bool.eq_true_of_not_eq_false bad
  simp only [Charge.rulesOut,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    at contradiction
  obtain ⟨excess,each⟩ := contradiction
  have all := sum_le_sum (s := Even.lifts π (point false)) fun t ht =>
    each _ (member n rule covers_verified ht)
  rw [sum_add_distrib,sum_add_distrib,sum_const,h.count,smul_eq_mul,← mul_sum,
    ← total_dot n,← total_dot n] at all
  have le := Nat.mul_le_mul_left c.factor (charge_bound π A B c)
  exact Nat.not_lt_of_le (all.trans (Nat.add_le_add_left le _)) excess

end ConductorDescent.Interval.Pentad
