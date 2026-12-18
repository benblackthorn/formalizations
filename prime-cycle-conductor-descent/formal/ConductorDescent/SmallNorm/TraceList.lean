module

public import ConductorDescent.SmallNorm.EqualPowers
public import ConductorDescent.Boundary.Trace

/-!
# Tracing a list of letters at least prime seven

Every occurrence has normalized trace at least minus one sixth.
A nonidentity occurrence contributes at most one sixtieth. Thus
a sum of large positive trace needs many copies of one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k : ℕ} [NeZero k] {X Y : Multiset ℂ}

/-- Sum of the normalized traces of the individual letters. -/
@[expose]
noncomputable def traceList (k : ℕ) [NeZero k] (X : Multiset ℂ) : ℂ :=
  (X.map (rootUnitMean k)).sum

theorem traceList_eq (hX : AllLetters k X) (hY : AllLetters k Y) (eq : X.sum = Y.sum) :
    traceList k X = traceList k Y := by
  unfold traceList rootUnitMean
  simp only [div_eq_mul_inv, Multiset.sum_map_mul_right, Multiset.sum_map_sum]
  apply congrArg (· * (Nat.totient k : ℂ)⁻¹)
  apply Finset.sum_congr rfl
  exact fun u _ => equal_powers (NeZero.pos k) hX hY eq (ZMod.val_coe_unit_coprime u)

theorem traceList_shift (hX : AllLetters k X) (hY : AllLetters k Y)
    (d : ℕ) (eq : X.sum = d + Y.sum) : traceList k X = d + traceList k Y := by
  have h : AllLetters k (Multiset.replicate d 1 + Y) := by
    intro z hz
    rcases Multiset.mem_add.mp hz with mem | mem
    · rw [(Multiset.mem_replicate.mp mem).2]
      exact one_pow k
    exact hY z mem
  have same := traceList_eq hX h (by rw [Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul, mul_one, eq])
  rw [same, traceList, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, root_unit_mean_one, mul_one]
  rfl

omit [NeZero k] in
private theorem low (least : 7 = k.minFac) (r : ℕ) (rp : r.Prime) (rd : r ∣ k) : 7 ≤ r :=
  least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)

omit [NeZero k] in
private theorem next (least : 7 = k.minFac) (r s : ℕ) (rp : r.Prime) (sp : s.Prime)
    (rd : r ∣ k) (rs : r < s) : 11 ≤ s := by
  have := low least r rp rd
  have test : ∀ i : Fin 11, 7 < i.val → ¬ i.val.Prime := by decide
  by_contra! h
  exact test ⟨s, h⟩ (by dsimp; omega) sp

theorem traceList_low (least : 7 = k.minFac) (hX : AllLetters k X) :
    -(X.card : ℝ) / 6 ≤ (traceList k X).re := by
  induction X using Multiset.induction_on with
  | empty => simp [traceList]
  | cons a X ih =>
    have ha := hX a (Multiset.mem_cons_self _ _)
    have bound : -1 / 6 ≤ (rootUnitMean k a).re := by
      by_cases ne : a = 1
      · rw [ne, root_unit_mean_one]
        norm_num
      have := root_unit_mean_re_lower ha ne (by decide : 1 < 7) (low least)
      norm_num at this
      linarith
    have tail := ih (fun z hz => hX z (Multiset.mem_cons.mpr (.inr hz)))
    rw [traceList, Multiset.map_cons, Multiset.sum_cons, Complex.add_re, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    unfold traceList at tail
    linarith

theorem traceList_high (least : 7 = k.minFac) (hX : AllLetters k X) :
    (traceList k X).re ≤ X.count 1 + (X.card : ℝ) / 60 := by
  induction X using Multiset.induction_on with
  | empty => simp [traceList]
  | cons a X ih =>
    have ha := hX a (Multiset.mem_cons_self _ _)
    have tail := ih (fun z hz => hX z (Multiset.mem_cons.mpr (.inr hz)))
    rw [traceList, Multiset.map_cons, Multiset.sum_cons, Complex.add_re, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    unfold traceList at tail
    by_cases ne : a = 1
    · rw [ne, root_unit_mean_one, Complex.one_re, Multiset.count_cons_self, Nat.cast_add,
        Nat.cast_one]
      linarith
    have bound := root_unit_mean_re_upper ha ne (by decide : 1 < 7) (by decide : 1 < 11)
      (low least) (fun r s rp sp rd _ => next least r s rp sp rd)
    norm_num at bound
    rw [Multiset.count_cons_of_ne (Ne.symm ne)]
    linarith

end ConductorDescent.SmallNorm
