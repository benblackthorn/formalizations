module

public import ConductorDescent.Boundary.Cosets
public import ConductorDescent.Boundary.Overlaps

/-!
# Counting and summing the products between the two cycles

Write a row as `F + aU` with disjoint supports. The second cycle can be indexed
using any `a` in its coset. At a right lag `t`, the terms in that coset go from the
support of `U` to the support of `F`. In the inverse coset they go the other way.
-/

public section

namespace ConductorDescent.Boundary

open Projection

universe u

private theorem inverse_distinct {k : ℕ} (ko : Odd k) {z : ℂ} (hz : IsLetter k z)
    (hne : z ≠ 1) : z ≠ z⁻¹ := by
  intro eq
  have nz : z ≠ 0 := letter_ne_zero ko.pos.ne' hz
  have square : z ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (z * ·) eq).trans (mul_inv_cancel₀ nz)
  have neg := (sq_eq_one_iff.mp square).resolve_left hne
  change z ^ k = 1 at hz
  rw [neg, ko.neg_pow, one_pow] at hz
  norm_num at hz

variable {G : Type u} {k p : ℕ}

private noncomputable def fixedBlock (pp : p.Prime) (A : G → ℂ) (i : G) : CycloRing p :=
  if h : A i ^ p = 1 then ⟨A i, root_in_ring pp h⟩ else 0

private theorem fixedBlock_coe (pp : p.Prime) (A : G → ℂ) (i : G) :
    (fixedBlock pp A i : ℂ) = if A i ^ p = 1 then A i else 0 := by
  unfold fixedBlock
  split_ifs <;> rfl

variable [Fintype G]

private theorem fixedBlock_weight (pp : p.Prime) {A : G → ℂ} {η : ℂ}
    (bag : (secondSites p A).val.map A = cycleBag p η)
    (norm : rowSum A = -1) : weight (fixedBlock pp A) = -1 := by
  have high : (∑ i ∈ secondSites p A, A i) = 0 := by
    change ((secondSites p A).val.map A).sum = 0
    rw [bag, cycle_sum pp]
  have low := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (fun i => A i ^ p = 1) A
  unfold secondSites at high
  rw [high, add_zero, Finset.sum_filter] at low
  apply Subtype.coe_injective
  simp only [weight, AddSubmonoidClass.coe_finsetSum, NegMemClass.coe_neg,
    OneMemClass.coe_one, fixedBlock_coe]
  exact low.trans norm

variable [DecidableEq G]

/-- Index the second block by exponents relative to any chosen multiplier `a`
with the right `p`th power. -/
private theorem arrange (pp : p.Prime) {A : G → ℂ} {η a : ℂ}
    (hη : η ≠ 0) (ha : a ≠ 0) (eq : a ^ p = η ^ p)
    (bag : (secondSites p A).val.map A = cycleBag p η) :
    ∃ u : Fin p → G, Function.Injective u ∧ cycleSites p u = secondSites p A ∧
      ∀ x, (cycleWord p u x : ℂ) = if A x ^ p = 1 then 0 else A x / a := by
  have label (b : Fin p) : ∃ i ∈ secondSites p A, A i = a * root p ^ b.val := by
    have mem := cycle_mem pp hη ((cycle_entry_power p a b pp.pos).trans eq)
    rw [← bag] at mem
    obtain ⟨i, hi, e⟩ := Multiset.mem_map.mp mem
    exact ⟨i, hi, e⟩
  choose u site form using label
  have inj : Function.Injective u := by
    intro i j e
    have q := congrArg A e
    rw [form, form] at q
    exact cycle_entry_injective pp ha q
  have support : cycleSites p u = secondSites p A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
      exact site b
    · rw [cycleSites_card u inj]
      exact le_of_eq (by simpa using congrArg Multiset.card bag)
  refine ⟨u, inj, support, fun x => ?_⟩
  split
  next e =>
    have out : x ∉ cycleSites p u := by simp [support, secondSites, e]
    rw [cycleWord_out u out]
    rfl
  next e =>
    have mem : x ∈ cycleSites p u := by simp [support, secondSites, e]
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp mem
    rw [cycleWord_site u inj b, form, mul_div_cancel_left₀ _ ha]
    rfl

variable [Group G]

omit [DecidableEq G] in
private theorem cosetPart_sum (A : G → ℂ) (t : G) (r : ℂ) :
    (cosetPart p A t r).sum =
      ∑ x, if (A x * star (A (x * t))) ^ p = r then A x * star (A (x * t)) else 0 := by
  simp only [cosetPart, products, rowBag, Multiset.filter_map, Function.comp_def]
  rw [← Finset.sum_filter]
  rfl

private theorem cosetPart_count (A : G → ℂ) (t : G) (r : ℂ) (S T : Finset G)
    (h : ∀ x, (A x * star (A (x * t))) ^ p = r ↔ x ∈ S ∧ x * t ∈ T) :
    (cosetPart p A t r).card = (selected S T t).card := by
  simp only [cosetPart, products, rowBag, Multiset.filter_map, Multiset.card_map,
    Function.comp_def, ← Finset.filter_val, Finset.card_val]
  apply congrArg Finset.card
  ext x
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Both orientations have the same number of contributing terms. The sums are
the two directed crossing sums with their respective phases restored. -/
theorem crossing_formulas (ko : Odd k) (pp : p.Prime)
    {A : G → ℂ} (hA : IsRow k A) (norm : rowSum A = -1)
    {η a : ℂ} (hη : IsLetter k η) (ha : IsLetter k a) (eq : a ^ p = η ^ p)
    (outside : a ^ p ≠ 1) (labels : ∀ x, A x ^ p = 1 ∨ A x ^ p = η ^ p)
    (bag : (secondSites p A).val.map A = cycleBag p η) :
    ∃ (u : Fin p → G) (F : G → CycloRing p), Function.Injective u ∧
      cycleSites p u = secondSites p A ∧ weight F = -1 ∧
      ∀ t : G,
        ((cosetPart p A t (a ^ p)).card + overlap (cycleSites p u) t = p ∧
          (cosetPart p A t (a ^ p)).sum =
            a * ↑(crossing (cycleWord p u) (fun i => conjugate pp (F i)) t)) ∧
        ((cosetPart p A t (a ^ p)⁻¹).card + overlap (cycleSites p u) t = p ∧
          (cosetPart p A t (a ^ p)⁻¹).sum =
            a⁻¹ * ↑(crossing F (fun i => conjugate pp (cycleWord p u i)) t)) := by
  have hk := ko.pos.ne'
  have nz : a ≠ 0 := letter_ne_zero hk ha
  have ne := pow_ne_zero p nz
  have sep := inverse_distinct ko (letter_pow ha) outside
  have inv : (a ^ p)⁻¹ ≠ 1 := fun e => outside (inv_eq_one.mp e)
  obtain ⟨u, inj, sites, moving⟩ := arrange pp (letter_ne_zero hk hη) nz eq bag
  refine ⟨u, fixedBlock pp A, inj, sites, fixedBlock_weight pp bag norm, fun t => ?_⟩
  rw [← eq] at labels
  let S := cycleSites p u
  have high (x : G) : x ∈ S ↔ A x ^ p ≠ 1 := by simp [S, sites, secondSites]
  have which (x : G) :
      ((A x * star (A (x * t))) ^ p = a ^ p ↔ x ∈ S ∧ x * t ∈ Sᶜ) ∧
      ((A x * star (A (x * t))) ^ p = (a ^ p)⁻¹ ↔ x ∈ Sᶜ ∧ x * t ∈ S) := by
    rw [product_power hk (hA _)]
    rcases labels x with e | e <;> rcases labels (x * t) with f | f <;>
      simp [high, e, f, outside, Ne.symm outside, Ne.symm inv, ne, sep, Ne.symm sep]
  have size : S.card = p := cycleSites_card u inj
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [cosetPart_count A t (a ^ p) S Sᶜ (fun x => (which x).1), outgoing_mass, size]
  · rw [cosetPart_sum, coe_crossing, crossing, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change _ = a * ((cycleWord p u x : ℂ) * star (fixedBlock pp A (x * t) : ℂ))
    simp only [moving, fixedBlock_coe, (which x).1, Finset.mem_compl, high]
    by_cases e : A x ^ p = 1 <;> by_cases f : A (x * t) ^ p = 1 <;>
      simp [e, f, ← mul_assoc]
    left
    field_simp
  · rw [cosetPart_count A t (a ^ p)⁻¹ Sᶜ S (fun x => (which x).2), incoming_mass, size]
  · rw [cosetPart_sum, coe_crossing, crossing, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change _ = a⁻¹ * ((fixedBlock pp A x : ℂ) * star (cycleWord p u (x * t) : ℂ))
    simp only [moving, fixedBlock_coe, (which x).2, Finset.mem_compl, high]
    by_cases e : A x ^ p = 1 <;> by_cases f : A (x * t) ^ p = 1 <;>
      simp [e, f, div_eq_mul_inv, star_mul', star_eq_inv hk ha]
    field_simp

end ConductorDescent.Boundary
