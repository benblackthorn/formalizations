module

public import PSDirectionData
import PSRare

/-! Bias of binary polynomials after arbitrary changes to their lower coefficients. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n d b : ℕ}

private theorem no_bias_above_one (f : Coeff n d) : ¬ BiasedCompletion 0 f := by
  rintro ⟨p, hp⟩
  have pos : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr Fintype.card_pos
  rw [pow_zero, div_one, uniformMean, abs_div, abs_of_pos pos] at hp
  refine hp.not_ge ((div_le_iff₀ pos).mpr ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have sign (a : F) : |bitSign a| = 1 := by
    unfold bitSign
    split <;> simp
  simp only [sign, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul, le_refl]

private def linearTerm (i : Fin n) : Term n 1 := ⟨{i}, (Finset.card_singleton i).le⟩

private theorem eval_unit_shift (f : Coeff n 1) (x : V n) (i : Fin n) :
    eval f (x + Pi.single i 1) = eval f x + f (linearTerm i) := by
  rw [← sub_eq_iff_eq_add', eval, eval, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single (linearTerm i)]
  · simp [mon, linearTerm, mul_add]
  · intro s hs
    have hi : i ∉ s.val := by
      intro h
      exact hs (Subtype.ext (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h, fun _ hj => Finset.card_le_one_iff.mp s.property hj h⟩))
    have he : mon (x + Pi.single i 1) s.val = mon x s.val := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi), add_zero]
    rw [he, sub_self]

private theorem biased_linear_vanishes {f : Coeff n 1} (hf : BiasedCompletion b f)
    (i : Fin n) : f (linearTerm i) = 0 := by
  obtain ⟨p, hp⟩ := hf
  have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases binary (f (linearTerm i)) with h | h
  · exact h
  have constant (x y : V n) : eval p x = eval p y := by
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero s.property), mon, Finset.prod_empty]
  let phase (x : V n) := bitSign (eval f x + eval p x)
  have flip (x : V n) : phase (x + Pi.single i 1) = -phase x := by
    unfold phase
    rw [eval_unit_shift, h, constant _ x, add_right_comm]
    rcases binary (eval f x + eval p x) with hz | hz <;>
      simp [hz, bitSign, show (1 : F) + 1 = 0 by decide]
  have eq := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : V n)) phase
  simp only [Equiv.coe_addRight, flip, Finset.sum_neg_distrib] at eq
  change 1 / (2 : ℝ) ^ b < |uniformMean phase| at hp
  rw [uniformMean, neg_eq_self.mp eq, zero_div, abs_zero] at hp
  exact absurd hp (not_lt.mpr (by positivity))

/-- A constant perturbation leaves a nonzero linear part balanced. -/
private theorem completion_tail_one : CompletionTail 1 := by
  refine ⟨1, Nat.one_pos, ?_⟩
  intro n b q _ hq
  rw [one_mul, pow_one] at hq
  let linear (y : V n) (s : Term n 1) := ∑ i ∈ s.val, y i
  apply rare_translate linear
  intro f
  rw [Rare, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) hq)) (one_mul _).le
  apply Fintype.card_le_one_iff.mpr
  intro y z
  apply Subtype.ext
  funext i
  have eq := (biased_linear_vanishes y.property i).trans (biased_linear_vanishes z.property i).symm
  simpa [linear, linearTerm] using eq

private theorem completion_tail_of_block
    (lists : DirectionListTail) (block : DirectionBlock) {t k h q r : ℕ}
    (hd : 1 ≤ d) (split : k + t = n) (hh : 1 ≤ h) (space : h + (2 * b + 1) ≤ k)
    (tail : Rare (fun g : Coeff t d => BiasedCompletion (2 * b + 1) g) r)
    (cost : k * h + q ≤ h * r) :
    Rare (fun f : Coeff n (d + 1) => BiasedCompletion b f) q := by
  obtain ⟨U, L, dim, cover⟩ := block n t k h d b split hh space
  let I := {a : Fin h → V k // LinearIndependent F (U.mkQ ∘ L ∘ a)}
  let Q (a : I) (f : Coeff n (d + 1)) :=
    ∀ i, BadDirection (2 * b + 1) f U (L (a.val i))
  refine rare_cover (k := h * r) Q ?_ ?_ ?_
  · intro f hf
    obtain ⟨a, ha, bad⟩ := cover f hf
    exact ⟨⟨a, ha⟩, bad⟩
  · intro a
    exact lists n t d h (2 * b + 1) r hd tail U (L ∘ a.val) dim a.property
  · have card : Fintype.card I ≤ 2 ^ (k * h) := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Fintype.card_fin, pow_mul]
    refine (Nat.mul_le_mul_right _ card).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) cost

private theorem le_twice_mul_div {m a : ℕ} (hm : 0 < m) (ha : 1 ≤ a / m) :
    a ≤ 2 * m * (a / m) := by
  calc
    a ≤ m * (a / m + 1) := (Nat.lt_mul_div_succ a hm).le
    _ ≤ m * (2 * (a / m)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

/-- The lists of shifts cost at most half the exponent, leaving at least `q` bits. -/
private theorem block_list_cost {C h t r q : ℕ} (hC : 0 < C)
    (hn : n ≤ 2 * (8 * C) * h) (ht : n ≤ 2 * t) (hr : t ^ d ≤ 2 * C * r)
    (large : 4 * h ≤ r) (hq : 64 * 2 ^ d * C ^ 2 * q ≤ n ^ (d + 1)) :
    2 * h * h + q ≤ h * r := by
  have lists : 2 * (2 * h * h) ≤ h * r := by
    rw [← mul_assoc, ← mul_assoc, show 2 * 2 = 4 from rfl, mul_comm _ h]
    exact Nat.mul_le_mul_left _ large
  have saving : 2 * q ≤ h * r := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 32 * 2 ^ d * C ^ 2 by positivity)
    calc
      _ = 64 * 2 ^ d * C ^ 2 * q := by
        rw [show 64 = 32 * 2 from rfl]
        ac_rfl
      _ ≤ n ^ (d + 1) := hq
      _ = n * n ^ d := pow_succ' n d
      _ ≤ 2 * (8 * C) * h * (2 * t) ^ d := Nat.mul_le_mul hn (Nat.pow_le_pow_left ht d)
      _ ≤ 2 * (8 * C) * h * (2 ^ d * (2 * C * r)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
      _ = _ := by
        rw [show 32 = 2 * 8 * 2 from rfl, sq]
        ac_rfl
  omega

private theorem completion_tail_succ (lists : DirectionListTail) (block : DirectionBlock)
    (hd : 1 ≤ d) (ih : CompletionTail d) : CompletionTail (d + 1) := by
  obtain ⟨C, hC, tail⟩ := ih
  refine ⟨64 * 2 ^ d * C ^ 2, by positivity, ?_⟩
  intro n b q hb hq
  by_cases zero : b = 0
  · subst b
    simp [Rare, no_bias_above_one]
  let h := n / (8 * C)
  let t := n - 2 * h
  let r := t ^ d / C
  have scale : 64 * C ≤ 64 * 2 ^ d * C ^ 2 :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_self_pow (by decide) C)
  have room : 2 * b + 1 ≤ h := by
    apply (Nat.le_div_iff_mul_le (show 0 < 8 * C by positivity)).mpr
    calc
      _ ≤ 8 * b * (8 * C) := Nat.mul_le_mul_right _ (by omega)
      _ = 64 * C * b := by
        rw [show 64 = 8 * 8 from rfl]
        ac_rfl
      _ ≤ n := (Nat.mul_le_mul_right _ scale).trans hb
  have small : 8 * (C * h) ≤ n := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have h_le_mul : h ≤ C * h := Nat.le_mul_of_pos_left _ hC
  have split : 2 * h + t = n := by unfold t; omega
  have dim : 4 * (C * h) ≤ t := by omega
  have bias : C * (2 * b + 1) ≤ t := (Nat.mul_le_mul_left C room).trans (by omega)
  have large : 4 * h ≤ r := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [mul_assoc, mul_comm h C]
    exact dim.trans (Nat.le_self_pow (by omega) _)
  have hn : n ≤ 2 * (8 * C) * h := le_twice_mul_div (by positivity) (by omega)
  have hr : t ^ d ≤ 2 * C * r := le_twice_mul_div hC (by omega)
  exact completion_tail_of_block lists block hd split (by omega) (by omega)
    (tail t (2 * b + 1) r bias (Nat.mul_div_le _ _))
    (block_list_cost hC hn (by omega) hr large hq)

/-- At each positive degree, one tail bound holds for all lower-degree perturbations. -/
theorem completion_tail :
    DirectionListTail → DirectionBlock → ∀ d : ℕ, 1 ≤ d → CompletionTail d := by
  intro lists block d hd
  induction d, hd using Nat.le_induction with
  | base => exact completion_tail_one
  | succ d hd ih => exact completion_tail_succ lists block hd ih

end PolynomialSums
