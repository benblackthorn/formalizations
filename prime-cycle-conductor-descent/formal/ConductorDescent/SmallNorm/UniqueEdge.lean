module

public import ConductorDescent.SmallNorm.EdgeRatios

/-!
# A label with a unique edge outside a prescribed set

Charge each edge once, and each exceptional edge once more. A covered
label receiving fewer than two charges has a unique, nonexceptional
edge. Its multiplicities at all lags count the directed rectangle
between two sets of sites.
-/

public section

namespace ConductorDescent.SmallNorm

open ConductorDescent.Interval Finset

universe u

/-- A weighted count of the fibers of a labeling. -/
theorem light_fiber {I : Type*} (D bad : Finset I) (f : I → ℂ)
    {T : Finset ℂ} (cover : T ⊆ D.image f) (size : D.card + bad.card < 2 * T.card) :
    ∃ c ∈ T, ∃ e ∈ D, e ∉ bad ∧ f e = c ∧ ∀ d ∈ D, f d = c → d = e := by
  have low : ∃ c ∈ T, (D.filter fun i => f i = c).card +
      (bad.filter fun i => f i = c).card < 2 := by
    by_contra! heavy
    have sum := sum_le_sum (s := T) heavy
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_card_fiberwise_eq_card_filter _ _ f,
      sum_card_fiberwise_eq_card_filter _ _ f] at sum
    have := card_filter_le D (fun i => f i ∈ T)
    have := card_filter_le bad (fun i => f i ∈ T)
    omega
  obtain ⟨c, hc, bound⟩ := low
  obtain ⟨e, he, eq⟩ := mem_image.mp (cover hc)
  have hit : e ∈ D.filter fun i => f i = c := mem_filter.mpr ⟨he, eq⟩
  have pos := card_pos.mpr ⟨e, hit⟩
  refine ⟨c, hc, e, he, ?_, eq, ?_⟩
  · intro mem
    have : 0 < (bad.filter fun i => f i = c).card := card_pos.mpr
      ⟨e, mem_filter.mpr ⟨mem, eq⟩⟩
    omega
  intro d hd h
  exact card_le_one_iff.mp (show (D.filter fun i => f i = c).card ≤ 1 by omega)
    (mem_filter.mpr ⟨hd, h⟩) hit

variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
theorem cuts_sizes (S T : Finset G) (t : G) :
    cuts S T t ≤ S.card ∧ cuts S T t ≤ T.card := by
  classical
  constructor
  · exact card_filter_le _ _
  exact card_le_card_of_injOn (· * t) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => mul_right_cancel e)

omit [Fintype G] in
private theorem diagonal {S T : Finset G} (dis : Disjoint S T) : cuts S T 1 = 0 := by
  classical
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun x hx =>
    disjoint_left.mp dis (mem_filter.mp hx).1 (by simpa using (mem_filter.mp hx).2)

theorem cuts_off [DecidableEq G] {S T : Finset G} (dis : Disjoint S T) :
    ∑ t ∈ univ.erase 1, cuts S T t = S.card * T.card := by
  have h := sum_erase_add univ (cuts S T) (mem_univ 1)
  rwa [diagonal dis, add_zero, cuts_sum] at h

end ConductorDescent.SmallNorm
