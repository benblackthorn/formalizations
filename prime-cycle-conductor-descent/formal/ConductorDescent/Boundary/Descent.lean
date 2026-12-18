module

public import ConductorDescent.Boundary.Cosets
import ConductorDescent.Boundary.Positions

/-!
# The crossing equations force prime-root entries

Assume a normalized first row has a cycle outside the prime alphabet.
If the second row uses neither that coset nor its inverse, divisibility
already fails. Otherwise the crossing counts give the overlap sum and the
crossing moments identify the two projected profiles up to reflection or
translation. Both alternatives contradict the parity of a nonzero fibre.
-/

public section

namespace ConductorDescent.Boundary

universe u v

open Projection

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

/-- Cancel the common multiplier in the pooled sum and use the crossing
counts to recover the sum of the two support overlaps. -/
private theorem combine_crossings [DecidableEq G] (n : Fintype.card G = 2 * p - 1)
    {S T : Finset G} (sizeS : S.card = p) (sizeT : T.card = p)
    {a : ℂ} (nz : a ≠ 0) {X Y : G → Multiset ℂ} {D E : G → CycloRing p}
    (pooled : ∀ t, (X t).sum + (Y t).sum = 0 ∧ p ∣ (X t).card + (Y t).card)
    (first : ∀ t, (X t).card + overlap S t = p ∧ (X t).sum = a * (D t : ℂ))
    (second : ∀ t, (Y t).card + overlap T t = p ∧ (Y t).sum = a * (E t : ℂ)) :
    (∀ t : G, t ≠ 1 → overlap S t + overlap T t = p) ∧ (∀ t, D t + E t = 0) := by
  constructor
  · intro t ht
    exact lag_sum_of_divisible (right_overlap_bounds n S sizeS t ht)
      (right_overlap_bounds n T sizeT t ht) (first t).1 (second t).1 (pooled t).2
  · intro t
    apply Subtype.coe_injective
    change ((D t + E t : CycloRing p) : ℂ) = 0
    rw [Subalgebra.coe_add]
    apply mul_left_cancel₀ nz
    rw [mul_add, mul_zero, ← (first t).2, ← (second t).2]
    exact (pooled t).1

variable {Q : Type v} [AddCommGroup Q] [Fintype Q] [Nontrivial Q]

private theorem first_row_descends {k : ℕ} (ko : Odd k) (dvd : p ∣ k)
    (pp : p.Prime) (n : Fintype.card G = 2 * p - 1)
    (π : G →* Multiplicative Q) (onto : Function.Surjective π)
    {A B : G → ℂ} (hA : IsRow k A) (hB : IsRow k B)
    (sA : rowSum A = -1) (sB : rowSum B = -1)
    (first : TwoCycles k p (1 ::ₘ rowBag A)) (second : TwoCycles k p (1 ::ₘ rowBag B))
    (four : ∀ t ≠ (1 : G), FourCycles k p (products t A + products t B + {1, 1})) :
    IsRow p A := by
  classical
  have : NeZero p := ⟨pp.ne_zero⟩
  have hk := ko.pos.ne'
  have po := ko.of_dvd_nat dvd
  obtain ⟨a, ha, la, ca⟩ := row_cosets pp first
  by_cases outside : a ^ p = 1
  · exact fun x => (la x).elim id (fun e => e.trans outside)
  exfalso
  obtain ⟨b, hb, lb, cb⟩ := row_cosets pp second
  have nz : a ≠ 0 := letter_ne_zero hk ha
  obtain ⟨u, F, hu, _, hF, partsA⟩ :=
    crossing_formulas ko pp hA sA ha ha rfl outside la (ca outside)
  have pooled := coset_lags hk pp hA hB four outside
  -- In the same coset the two cycles can be indexed with the same multiplier.
  by_cases same : a ^ p = b ^ p
  · obtain ⟨v, H, hv, _, hH, partsB⟩ :=
      crossing_formulas ko pp hB sB hb ha same outside lb (cb (same ▸ outside))
    obtain ⟨overlap, cross⟩ := combine_crossings n (cycleSites_card u hu)
      (cycleSites_card v hv) nz pooled (fun t => (partsA t).1) (fun t => (partsB t).1)
    obtain ⟨c, h⟩ := equal_sign_projected_locations π pp u v F H hF hH cross
    apply profile_obstruction po n π onto _ _ overlap c
    right
    apply profile_equiv π hu hv (Equiv.refl _) (Equiv.subLeft c)
    intro j
    rw [Equiv.refl_apply, Equiv.subLeft_apply, ← h j]
    abel
  -- In the inverse coset use the reverse crossing formula for the second row.
  by_cases opposite : a ^ p = (b ^ p)⁻¹
  · have inv : IsLetter k a⁻¹ := (invPhase ⟨a, ha⟩).2
    have eq : (a⁻¹) ^ p = b ^ p := by rw [inv_pow, opposite, inv_inv]
    have out : (a⁻¹) ^ p ≠ 1 := by rw [inv_pow]; exact fun e => outside (inv_eq_one.mp e)
    obtain ⟨v, H, hv, _, hH, partsB⟩ :=
      crossing_formulas ko pp hB sB hb inv eq out lb (cb (eq ▸ out))
    have reverse (t : G) := (partsB t).2
    simp only [inv_pow, inv_inv] at reverse
    obtain ⟨overlap, cross⟩ := combine_crossings n (cycleSites_card u hu)
      (cycleSites_card v hv) nz pooled (fun t => (partsA t).1) reverse
    obtain ⟨c, h⟩ := opposite_sign_projected_locations π pp u v F H hF hH cross
    apply profile_obstruction po n π onto _ _ overlap (-c)
    left
    apply profile_equiv π hu hv (Equiv.neg _) (Equiv.addRight (-c))
    intro j
    change project π (v (-j)) = project π (u j) + -c
    rw [← h j]
    abel
  -- With neither orientation present the second row contributes no terms in this coset.
  have low := pp.two_le
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne (1 : G)
  have divisible := (pooled t).2
  rw [cosetPart_empty hk hB lb outside same opposite, Multiset.card_zero, add_zero] at divisible
  have bounds := right_overlap_bounds n _ (cycleSites_card u hu) t ht
  have mass := (partsA t).1.1
  have large := Nat.le_of_dvd (by omega) divisible
  omega

/-- Once all cycles have a common prime length, the crossing argument works for
any prime divisor of the alphabet order. A nontrivial finite abelian quotient
suffices to compare the two support profiles. -/
theorem descent_from_cycles {k : ℕ} (ko : Odd k) (dvd : p ∣ k) (pp : p.Prime)
    (n : Fintype.card G = 2 * p - 1) (π : G →* Multiplicative Q) (onto : Function.Surjective π)
    {A B : G → ℂ} (hA : IsRow k A) (hB : IsRow k B)
    (sA : rowSum A = -1) (sB : rowSum B = -1)
    (first : TwoCycles k p (1 ::ₘ rowBag A)) (second : TwoCycles k p (1 ::ₘ rowBag B))
    (four : ∀ t ≠ (1 : G), FourCycles k p (products t A + products t B + {1, 1})) :
    IsRow p A ∧ IsRow p B := by
  refine ⟨first_row_descends ko dvd pp n π onto hA hB sA sB first second four,
    first_row_descends ko dvd pp n π onto hB hA sB sA second first ?_⟩
  intro t ht
  rw [add_comm (products t B)]
  exact four t ht

/-- Over any index group with a nontrivial finite abelian quotient, normalized
boundary pairs already have prime-root entries. -/
theorem prime_letters {k : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) (π : G →* Multiplicative Q) (onto : Function.Surjective π)
    (A B : G → ℂ) (hA : IsRow k A) (hB : IsRow k B)
    (sA : rowSum A = -1) (sB : rowSum B = -1) (pair : LagEquations A B) :
    IsRow p A ∧ IsRow p B := by
  have pp : p.Prime := least ▸ Nat.minFac_prime (by omega)
  have first := completed_row least pp ko n hA sA
  have second := completed_row least pp ko n hB sB
  exact descent_from_cycles ko (least ▸ Nat.minFac_dvd k) pp n π onto hA hB sA sB first second
    (corrected_cycles ko least pp n hA hB pair first second)

end ConductorDescent.Boundary
