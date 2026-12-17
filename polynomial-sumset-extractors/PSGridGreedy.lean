module

public import PSGridSampleData
import Mathlib.Algebra.Field.ZMod

/-! Choosing high-scoring points outside the spans of several independent lists. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n a r p H e : ℕ}

private theorem exists_high_score {S bad : Finset (V n)} {g : V n → ℝ}
    (hg : ∀ x ∈ S, |g x| ≤ 1) (hsub : bad ⊆ S)
    (hsmall : bad.card * 2 ^ (e + 3) < S.card) :
    ∃ x ∈ S, x ∉ bad ∧ gridMean S g - 1 / (4 * (2 : ℝ) ^ e) ≤ g x := by
  have hlt : bad.card < S.card :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans_lt hsmall
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S \ bad) g
    (Finset.sdiff_nonempty_of_card_lt_card hlt)
  obtain ⟨hxS, hxgood⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, hxS, hxgood, ?_⟩
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxS⟩)
  rw [sub_le_iff_le_add, gridMean, div_le_iff₀ hpos, add_mul]
  calc
    ∑ y ∈ S, g y ≤ ∑ y ∈ S, (g x + if y ∈ bad then 2 else 0) := by
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases h : y ∈ bad
      · rw [ite_eq_left h]
        calc
          g y ≤ 1 := (abs_le.mp (hg y hy)).2
          _ = -1 + 2 := by rw [← one_add_one_eq_two, ← add_assoc, neg_add_cancel, zero_add]
          _ ≤ _ := add_le_add_left (abs_le.mp (hg x hxS)).1 _
      · rw [ite_eq_right h, add_zero]
        exact hmax y (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    _ = g x * S.card + (bad.card : ℝ) * 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (g x)]
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hb : bad.card * 2 * (4 * 2 ^ e) ≤ S.card := by
        rw [mul_assoc, ← mul_assoc 2 4, mul_comm (2 * 4)]
        rw [pow_add] at hsmall
        exact hsmall.le
      exact_mod_cast hb

private theorem choose_outside_spans {κ : Type} [Fintype κ] [Nonempty κ]
    {S : Finset (V n)} {g : V n → ℝ} (hS : GridSpread p H S)
    (hg : ∀ x ∈ S, |g x| ≤ 1) (hκ : Fintype.card κ * 2 ^ (e + 3) ≤ 2 ^ H)
    (W : κ → Submodule F (V n)) (hW : ∀ b, Module.finrank F (W b) ≤ p) :
    ∃ x ∈ S, (∀ b, x ∉ W b) ∧ gridMean S g - 1 / (4 * (2 : ℝ) ^ e) ≤ g x := by
  let hit (b : κ) := S.filter fun x => x ∈ W b
  let bad := Finset.univ.biUnion hit
  have hsub : bad ⊆ S := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hhit (b : κ) : (hit b).card * 2 ^ H < S.card := by
    apply hS _ (Finset.filter_subset _ _)
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (hW b)
    exact fun _ hx => (Finset.mem_filter.mp hx).2
  have hsmall : bad.card * 2 ^ (e + 3) < S.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card κ)
    calc
      _ = bad.card * (Fintype.card κ * 2 ^ (e + 3)) := Nat.mul_left_comm _ _ _
      _ ≤ bad.card * 2 ^ H := Nat.mul_le_mul_left _ hκ
      _ ≤ (∑ b, (hit b).card) * 2 ^ H := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ b, (hit b).card * 2 ^ H := Finset.sum_mul _ _ _
      _ < ∑ _b : κ, S.card := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun b _ => hhit b)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨x, hx, hgood, hscore⟩ := exists_high_score hg hsub hsmall
  refine ⟨x, hx, fun b hb => hgood ?_, hscore⟩
  exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hb⟩⟩

private theorem independent_extend {U : Fin a → V n} {X : Fin r → V n} {x : V n}
    (h : LinearIndependent F (Sum.elim U X))
    (hx : x ∉ Submodule.span F (Set.range (Sum.elim U X))) :
    LinearIndependent F (Sum.elim U (Fin.cons x X)) := by
  have hdim := finrank_span_eq_card h
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdim
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, ← Nat.add_assoc, Set.Sum.elim_range, Fin.range_cons, Set.union_insert,
    ← Set.Sum.elim_range, ← hdim]
  apply Nat.succ_le_of_lt
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono (Set.subset_insert _ _)) ?_
  exact fun hle => hx (hle (Submodule.subset_span (Set.mem_insert _ _)))

/-- One list extends every fixed list while preserving linear independence.
Each new point scores at least the original mean minus 1 / (4 · 2ᵉ). -/
theorem grid_greedy : GridGreedy := by
  intro κ _ _ n a r p H e hp hκ S U g hS hU hg
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun k => Fin.elim0 k, fun b => ?_, fun k => Fin.elim0 k⟩
    apply (linearIndependent_equiv (Equiv.sumEmpty (Fin a) (Fin 0)).symm).mp
    exact hU b
  | succ r ih =>
    have hr : a + r ≤ p := Nat.le_of_succ_le hp
    obtain ⟨X, hX, hind, hscore⟩ := ih hr
    let W (b : κ) := Submodule.span F (Set.range (Sum.elim (U b) X))
    have hW (b : κ) : Module.finrank F (W b) ≤ p := by
      simpa only [W, finrank_span_eq_card (hind b), Fintype.card_sum, Fintype.card_fin]
        using hr
    obtain ⟨x, hx, hout, hxscore⟩ := choose_outside_spans hS hg hκ W hW
    refine ⟨Fin.cons x X, ?_, fun b => independent_extend (hind b) (hout b), ?_⟩
    · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro hx hX
    · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using
        And.intro hxscore hscore

end PolynomialSums
