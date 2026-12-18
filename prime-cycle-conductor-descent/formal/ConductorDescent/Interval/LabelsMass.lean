module

public import ConductorDescent.Interval.LabelsMarked
import ConductorDescent.Interval.Normalization

/-!
# Counting by labels on a corrected list

Both corrections have label zero. Every selected collection of
differences collects complete cycles and so has cardinality divisible
by the prime length. No integral lift is needed for this property.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} {J : Type v} {W V : G → ℂ}

theorem phase_card (hp : 0 < p) [Fintype (Phase p)] :
    Fintype.card (Phase p) = p := by
  have card := encard_roots hp
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at card
  exact Nat.cast_injective card

theorem selected {I : Type u} [Fintype I] {F : I → ℂ}
    (hp : 0 < p) (decomp : SplitsIntoCycles j p F) (a : I → Label k)
    (labels : ∀ i, value (a i) = F i ^ p) (P : Label k → Prop) :
    p ∣ (univ.filter fun i => P (a i)).card := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots hp)).fintype
  obtain ⟨c, _, e, row⟩ := decomp
  let w : Phase p := ⟨1, one_pow p⟩
  have const (i : Fin j) (z : Phase p) : a (e (i, z)) = a (e (i, w)) := by
    apply value_injective
    rw [labels, labels, row, row, mul_pow, mul_pow, z.2, w.2]
  rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [const, sum_const, card_univ, phase_card hp, smul_eq_mul, ← mul_sum]
  exact dvd_mul_right _ _

variable [Group G] (A : Marked k p J W) (B : Marked k p J V)

/-- Read a directed difference at each occurrence, zero at either correction. -/
@[expose]
noncomputable def direction (t : G) : Option G ⊕ Option G → Label k :=
  Sum.elim (fun i => i.elim 0 (fun x => gap A.code (A.slots.slot x) (A.slots.slot (x * t))))
    (fun i => i.elim 0 (fun x => gap B.code (B.slots.slot x) (B.slots.slot (x * t))))

omit [Group G] in
private theorem product (row : IsRow k W) (x y : G) :
    value (gap A.code (A.slots.slot x) (A.slots.slot y)) = (W x * star (W y)) ^ p := by
  rw [gap, value_sub, A.at_site, A.at_site, star_eq_inv A.hk (row y),
    ← div_eq_mul_inv, div_pow]

theorem direction_value (l : IsRow k W) (r : IsRow k V)
    (t : G) (i : Option G ⊕ Option G) :
    value (direction A B t i) = correctedList W V t i ^ p := by
  rcases i with (_ | x) | (_ | x)
  · exact value_zero.trans (one_pow _).symm
  · exact product A l _ _
  · exact value_zero.trans (one_pow _).symm
  · exact product B r _ _

variable [Fintype G]

theorem divisible (hp : 0 < p) (l : IsRow k W) (r : IsRow k V)
    (cycles : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t)) :
    Slots.Divisible A.slots B.slots A.code B.code := by
  intro d hd t
  by_cases ht : t = 1
  · simp [ht, Slots.terms, gap, hd.symm]
  have h := selected hp (cycles t ht) _ (direction_value A B l r t) (· = d)
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at h
  simp [Slots.terms, direction, card_filter, hd.symm, -sum_boole] at h ⊢
  convert! h using 1

end ConductorDescent.Interval.Labels
