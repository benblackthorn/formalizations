module

public import ConductorDescent.Statements.FirstExamples
import ConductorDescent.ShortSums.Overlaps
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Weights
import ConductorDescent.Boundary.Roots

/-!
# Two different lag tests on five sites

Use a primitive fifteenth root to check the two exponent tables.
At lag two, a triangle through exponent six would also contain one.
The element at exponent one is missing.
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval

namespace FiveSites

variable (ξ : ℂ)

private abbrev Word := Fin 5 → Fin 15

private def leftCode : Word := ![5, 1, 6, 11, 10]
private def rightCode : Word := ![5, 6, 10, 1, 11]

private noncomputable def word (a : Word) (x : Multiplicative (ZMod 5)) : ℂ :=
  ξ ^ (a x.toAdd).val

private def extend (a : Word) (x : Option (Multiplicative (ZMod 5))) : Fin 15 :=
  x.elim 0 (fun j => a j.toAdd)

private def triangle (b : Fin 5) (j : Fin 3) : Fin 15 :=
  ⟨b.val + 5 * j.val, by omega⟩

private def histogram {I : Type} [Fintype I] (a : I → Fin 15) (j : Fin 15) : ℕ :=
  (Finset.univ.filter fun i => a i = j).card

private theorem split_codes (prim : IsPrimitiveRoot ξ 15) {I : Type} [Fintype I] {h : ℕ}
    (a : I → Fin 15) (b : Fin h → Fin 5) (A : I → ℂ)
    (ha : ∀ i, A i = ξ ^ (a i).val)
    (matchCounts : ∀ j, histogram a j =
      histogram (fun x : Fin h × Fin 3 => triangle (b x.1) x.2) j) :
    SplitsIntoCycles h 3 A := by
  have tri : IsPrimitiveRoot (ξ ^ 5) 3 := prim.pow (by decide) rfl
  obtain ⟨e, he⟩ := index_roots tri
  let w (x : Fin h × Fin 3) := triangle (b x.1) x.2
  have eq : rowBag (fun x => ξ ^ (w x).val) = rowBag A := by
    ext z
    rw [count_rowBag, count_rowBag]
    have atZ (i j : Fin 15) : ξ ^ i.val = ξ ^ j.val ↔ i = j :=
      ⟨fun m => Fin.ext (prim.pow_inj i.isLt j.isLt m), by rintro rfl; rfl⟩
    by_cases mem : z ∈ roots 15
    · obtain ⟨j, hj, rfl⟩ := prim.eq_pow_of_pow_eq_one mem
      let i : Fin 15 := ⟨j, hj⟩
      simp only [occurrences, ha, show j = i.val from rfl, atZ]
      exact (matchCounts i).symm
    · have notAt (i : Fin 15) : ξ ^ i.val ≠ z :=
        fun t => mem (t ▸ letter_pow prim.pow_eq_one)
      simp [occurrences, ha, notAt]
  obtain ⟨u, hu⟩ := match_bags eq
  refine ⟨fun i => ξ ^ (b i).val, fun i =>
    Complex.norm_eq_one_of_pow_eq_one (letter_pow prim.pow_eq_one) (by decide),
    ((Equiv.refl _).prodCongr e.symm).trans u, fun i z => ?_⟩
  change A (u (i, e.symm z)) = _
  rw [hu]
  change ξ ^ ((b i).val + 5 * (e.symm z).val) = _
  rw [pow_add, pow_mul]
  rw [← he, e.apply_symm_apply]

private theorem row_triangles (prim : IsPrimitiveRoot ξ 15) (a : Word)
    (which : a = leftCode ∨ a = rightCode) :
    SplitsIntoCycles 2 3 (completedRow (word ξ a)) := by
  refine split_codes ξ prim (extend a) ![0, 1] _ ?_ ?_
  · rintro (_ | x)
    · exact (pow_zero _).symm
    · rfl
  rcases which with rfl | rfl <;> decide

private abbrev tick := (Multiplicative.ofAdd 1 : CyclicTime 5)

private abbrev Sites := Option (CyclicTime 5) ⊕ Option (CyclicTime 5)

private def gaps (a : Word) (t : CyclicTime 5) (x : Option (CyclicTime 5)) : Fin 15 :=
  x.elim 0 fun j => a j.toAdd - a (j*t).toAdd

private def labels (t : CyclicTime 5) : Sites → Fin 15 :=
  Sum.elim (gaps leftCode t) (gaps rightCode t)

private noncomputable def placed (t : CyclicTime 5) :=
  correctedList (word ξ leftCode) (word ξ rightCode) t

private theorem encode (prim : IsPrimitiveRoot ξ 15) (t : CyclicTime 5) (x : Sites) :
    placed ξ t x = ξ ^ (labels t x).val := by
  have diff (i j : Fin 15) : ξ ^ i.val * star (ξ ^ j.val) = ξ ^ (i - j).val := by
    have hj : ξ ^ j.val ∈ roots 15 := letter_pow prim.pow_eq_one
    rw [star_eq_inv (by decide : 15 ≠ 0) hj, ← div_eq_mul_inv,
      div_eq_iff (letter_ne_zero (by decide : 15 ≠ 0) hj), ← pow_add]
    refine Eq.trans ?_ (pow_mod_orderOf _ _)
    rw [← prim.eq_orderOf, ← Fin.val_add, sub_add_cancel]
  rcases x with ((_ | j) | (_ | j))
  · exact (pow_zero _).symm
  · exact diff (leftCode j.toAdd) (leftCode (j*t).toAdd)
  · exact (pow_zero _).symm
  · exact diff (rightCode j.toAdd) (rightCode (j*t).toAdd)

private theorem at_index (prim : IsPrimitiveRoot ξ 15) (t : CyclicTime 5) (j : Fin 15) :
    occurrences (placed ξ t) (ξ ^ j.val) = histogram (labels t) j := by
  have eq (i : Fin 15) : ξ ^ i.val = ξ ^ j.val ↔ i = j :=
    ⟨fun m => Fin.ext (prim.pow_inj i.isLt j.isLt m), by rintro rfl; rfl⟩
  simp only [occurrences, histogram, encode ξ prim, eq]

private theorem negative (prim : IsPrimitiveRoot ξ 15) (a : Word)
    (which : a = leftCode ∨ a = rightCode) : rowSum (word ξ a) = -1 := by
  obtain ⟨c, _, e, he⟩ := row_triangles ξ prim a which
  obtain ⟨u, _⟩ := index_roots (show IsPrimitiveRoot (ξ ^ 5) 3 from prim.pow (by decide) rfl)
  let := Fintype.ofEquiv _ u
  have z : ∑ i, completedRow (word ξ a) i = 0 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [he, ← Finset.mul_sum, roots_sum (by decide : 1 < 3), mul_zero, Finset.sum_const_zero]
  rw [Fintype.sum_option] at z
  exact eq_neg_of_add_eq_zero_right z

private theorem histogram_at_two :
    0 < histogram (labels (tick*tick)) 6 ∧ 0 < histogram (labels (tick*tick)) 11 ∧
    histogram (labels (tick*tick)) 1 = 0 := by decide +kernel

private theorem no_triangle {I : Type} [Fintype I] (prim : IsPrimitiveRoot ξ 15)
    (M : I → ℂ) (six : 0 < occurrences M (ξ ^ 6)) (one : occurrences M ξ = 0) :
    ¬ SplitsIntoCycles 4 3 M := by
  rintro ⟨c, _, e, he⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp six
  obtain ⟨⟨i, z⟩, rfl⟩ := e.surjective j
  have hit := (he i z).symm.trans (Finset.mem_filter.mp hj).2
  have z3 : z.val ^ 3 = 1 := z.property
  let w : ↥(roots 3) := ⟨z.val * ξ ^ 10, by
    change (z.val * ξ ^ 10) ^ 3 = 1
    rw [mul_pow, z3, one_mul, ← pow_mul, prim.pow_eq_one_iff_dvd]
    decide⟩
  have appears : M (e (i, w)) = ξ := by
    rw [he, show w.val = z.val * ξ ^ 10 from rfl, ← mul_assoc, hit, ← pow_add]
    exact (pow_succ ξ 15).trans (by rw [prim.pow_eq_one, one_mul])
  have pos : 0 < occurrences M ξ :=
    Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, appears⟩⟩
  exact pos.ne' one

end FiveSites

open FiveSites

/-- The outside overlaps sum to three at every nonzero lag, but the splitting fails at lag two. -/
theorem example_lags_at_five :
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let A := rowOfFive ξ ![5, 1, 6, 11, 10]
    let B := rowOfFive ξ ![5, 6, 10, 1, 11]
    let t := (Multiplicative.ofAdd 1 : CyclicTime 5)
    let L := correctedList A B t
    let M := correctedList A B (t * t)
    IsRow 15 A ∧ IsRow 15 B ∧ rowSum A = -1 ∧ rowSum B = -1 ∧
    (∀ i, A i ^ 3 ≠ 1 ↔ i.toAdd ∈ ({1, 2, 3} : Finset (ZMod 5))) ∧
    (∀ i, B i ^ 3 ≠ 1 ↔ i.toAdd ∈ ({1, 3, 4} : Finset (ZMod 5))) ∧
    (∀ s : CyclicTime 5, s ≠ 1 → outsideOverlap 3 A s + outsideOverlap 3 B s = 3) ∧
    SplitsIntoCycles 4 3 L ∧
    (∀ j : Fin 15, occurrences L (ξ ^ j.val) =
      if j.val % 5 = 0 then 2 else if j.val % 5 ∈ [1, 4] then 1 else 0) ∧
    0 < occurrences M (ξ ^ 6) ∧ 0 < occurrences M (ξ ^ 11) ∧
    occurrences M ξ = 0 ∧ ¬ SplitsIntoCycles 4 3 M := by
  intro ξ prim A B t L M
  have left : A = word ξ leftCode := by
    have c : ∀ i : CyclicTime 5, (![5, 1, 6, 11, 10] : Fin 5 → ℕ) i.toAdd =
        (leftCode i.toAdd).val := by decide +kernel
    exact funext fun i => congrArg (ξ ^ ·) (c i)
  have right : B = word ξ rightCode := by
    have c : ∀ i : CyclicTime 5, (![5, 6, 10, 1, 11] : Fin 5 → ℕ) i.toAdd =
        (rightCode i.toAdd).val := by decide +kernel
    exact funext fun i => congrArg (ξ ^ ·) (c i)
  have hl : L = placed ξ tick := by unfold L; rw [left, right]; rfl
  have hm : M = placed ξ (tick*tick) := by unfold M; rw [left, right]; rfl
  rw [hl, hm, left, right]
  have hr (a : Word) : IsRow 15 (word ξ a) := fun _ => letter_pow prim.pow_eq_one
  have test (a : Word) (i : CyclicTime 5) :
      word ξ a i ^ 3 ≠ 1 ↔ ¬ 15 ∣ (a i.toAdd).val * 3 := by
    rw [word, ← pow_mul, ne_eq, prim.pow_eq_one_iff_dvd]
  refine ⟨hr _, hr _, negative ξ prim _ (.inl rfl), negative ξ prim _ (.inr rfl),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [test]
    decide +kernel
  · simp only [test]
    decide +kernel
  · simp only [outsideOverlap, test]
    decide +kernel
  · exact split_codes ξ prim (labels tick) ![0, 0, 1, 4] _ (encode ξ prim tick) (by decide +kernel)
  · simp only [at_index ξ prim]
    decide +kernel
  · have h := histogram_at_two
    have six : 0 < occurrences (placed ξ (tick*tick)) (ξ ^ 6) :=
      (at_index ξ prim _ 6).symm ▸ h.1
    have eleven : 0 < occurrences (placed ξ (tick*tick)) (ξ ^ 11) :=
      (at_index ξ prim _ 11).symm ▸ h.2.1
    have one : occurrences (placed ξ (tick*tick)) ξ = 0 := by
      simpa using (at_index ξ prim (tick*tick) 1).trans h.2.2
    exact ⟨six, eleven, one, no_triangle ξ prim _ six one⟩

theorem example_lags_at_five_statement : ExampleLagsAtFive := example_lags_at_five

namespace Examples

/-- The two rows above give the hypotheses of the single-lag overlap theorem. -/
theorem one_lag_at_five :
    ∃ A B : (Multiplicative (ZMod 5) → ℂ), IsRow 15 A ∧ IsRow 15 B ∧
      A (Multiplicative.ofAdd 1) ^ 3 ≠ 1 ∧
      outsideOverlap 3 A (Multiplicative.ofAdd 1) +
        outsideOverlap 3 B (Multiplicative.ofAdd 1) = 3 := by
  have prim := root_primitive 15 (by decide)
  have row (a : Word) : IsRow 15 (word (root 15) a) := fun _ => letter_pow prim.pow_eq_one
  have ne : word (root 15) leftCode tick ^ 3 ≠ 1 := by
    change (root 15 ^ 1) ^ 3 ≠ 1
    rw [pow_one, ne_eq, prim.pow_eq_one_iff_dvd]
    decide
  refine ⟨_, _, row leftCode, row rightCode, ne, ?_⟩
  have lag := split_codes _ prim (labels tick) ![0, 0, 1, 4] _
    (encode _ prim tick) (by decide +kernel)
  exact (two_overlaps 15 3 _ (by decide) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_multiplicative, ZMod.card]) _ _ (row _) (row _)
    (row_triangles _ prim _ (.inl rfl)) (row_triangles _ prim _ (.inr rfl))
    tick (by decide) lag _ ne).1

end Examples
end ConductorDescent
