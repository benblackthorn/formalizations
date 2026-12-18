module

public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.Realization

/-!
# The same cycles on sites and in multisets

The phase of a cycle is its entry at the root one. In particular each
phase belongs to the row alphabet. All substitutions below preserve
multiplicities, even when two cycles coincide.
-/

public section

namespace ConductorDescent.ShortSums

open Boundary ConductorDescent.Interval

universe u

variable {I : Type u} [Fintype I] {k p h : ℕ} {A : I → ℂ}

/-- Collecting the occurrences in a partition gives one bag per cycle. -/
theorem bags_of_cycles (hp : 0 < p) (row : IsRow k A) (sp : SplitsIntoCycles h p A) :
    ∃ c : Fin h → ℂ, (∀ i, IsLetter k (c i)) ∧ rowBag A = ∑ i, cycleBag p (c i) := by
  obtain ⟨c, _, e, he⟩ := sp
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨f, hf⟩ := index_roots (root_primitive p hp.ne')
  refine ⟨c, ?_, ?_⟩
  · intro i
    let one : ↥(roots p) := ⟨1, one_pow _⟩
    have := row (e (i, one))
    rw [he, show one.val = 1 from rfl, mul_one] at this
    exact this
  rw [← cycle_product]
  ext z
  rw [count_rowBag, count_rowBag, occurrences, occurrences, Finset.card_filter,
    Finset.card_filter]
  symm
  apply Fintype.sum_equiv (((Equiv.refl _).prodCongr f).trans e)
  rintro ⟨i, j⟩
  simp [he, hf]

/-- A completed partition gives the two translated cycles in the row argument. -/
theorem two_of_split (pp : p.Prime) (row : IsRow k A)
    (sp : SplitsIntoCycles 2 p (completedRow A)) : TwoCycles k p (1 ::ₘ rowBag A) := by
  have letters : IsRow k (completedRow A) := by
    rintro (_ | x)
    · exact one_pow k
    · exact row x
  obtain ⟨c, hc, eq⟩ := bags_of_cycles pp.pos letters sp
  rw [Interval.Assembly.completed, Fin.sum_univ_two] at eq
  exact ⟨_, _, hc 0, hc 1, eq⟩

/-- Conversely the two bags recover the partition on the completed row. -/
theorem split_of_two (hk : k ≠ 0) (pp : p.Prime)
    (two : TwoCycles k p (1 ::ₘ rowBag A)) : SplitsIntoCycles 2 p (completedRow A) := by
  obtain ⟨a, b, ha, hb, eq⟩ := two
  apply realize_cycles pp.pos ![a, b]
  · intro i
    fin_cases i
    · exact Complex.norm_eq_one_of_pow_eq_one ha hk
    · exact Complex.norm_eq_one_of_pow_eq_one hb hk
  rw [Interval.Assembly.completed, Fin.sum_univ_two]
  exact eq

/-- Each completed partition has sum zero. -/
theorem sum_of_two (pp : p.Prime) (two : TwoCycles k p (1 ::ₘ rowBag A)) : rowSum A = -1 := by
  obtain ⟨a, b, _, _, eq⟩ := two
  have e := congrArg Multiset.sum eq
  rw [Multiset.sum_cons, Multiset.sum_add, cycle_sum pp, cycle_sum pp, add_zero] at e
  exact eq_neg_of_add_eq_zero_right e

variable {G : Type u} [Group G] [Fintype G] {B C : G → ℂ} {t : G}

/-- The two corrections occupy the two extra sites of the corrected list. -/
theorem corrected_bag (B C : G → ℂ) (t : G) :
    rowBag (correctedList B C t) = products t B + products t C + {1, 1} := by
  ext z
  rw [show ({1, 1} : Multiset ℂ) = 1 ::ₘ {1} from rfl]
  simp only [products, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton,
    count_rowBag, occurrences, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_option]
  simp [correctedList, completedRow, eq_comm, add_assoc, add_left_comm, add_comm]

/-- Collect the four cycles of the lag into two pairs. -/
theorem four_of_split (pp : p.Prime) (hb : IsRow k B) (hc : IsRow k C)
    (sp : SplitsIntoCycles 4 p (correctedList B C t)) :
    FourCycles k p (products t B + products t C + {1, 1}) := by
  have letters : IsRow k (correctedList B C t) := by
    rintro ((_ | x) | (_ | x))
    · exact one_pow k
    · exact letter_product_star (hb x) (hb (x * t))
    · exact one_pow k
    · exact letter_product_star (hc x) (hc (x * t))
  obtain ⟨c, hc, eq⟩ := bags_of_cycles pp.pos letters sp
  refine ⟨_, _, ⟨_, _, hc 0, hc 1, rfl⟩, ⟨_, _, hc 2, hc 3, rfl⟩, ?_⟩
  rw [corrected_bag, Fin.sum_univ_four] at eq
  rw [eq, add_assoc]

/-- Recover the four cycles of a corrected list from the lag decomposition. -/
theorem split_of_four (hk : k ≠ 0) (pp : p.Prime)
    (four : FourCycles k p (products t B + products t C + {1, 1})) :
    SplitsIntoCycles 4 p (correctedList B C t) := by
  obtain ⟨_, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩, eq⟩ := four
  apply realize_cycles pp.pos ![a, b, c, d]
  · intro i
    fin_cases i
    · exact Complex.norm_eq_one_of_pow_eq_one ha hk
    · exact Complex.norm_eq_one_of_pow_eq_one hb hk
    · exact Complex.norm_eq_one_of_pow_eq_one hc hk
    · exact Complex.norm_eq_one_of_pow_eq_one hd hk
  rw [corrected_bag, Fin.sum_univ_four, eq, ← add_assoc]
  rfl

end ConductorDescent.ShortSums
