module

public import ConductorDescent.Interval.Crossings

/-!
# Right-lag projections

For a homomorphism onto a quotient, the mass of the products over
one fibre of lags is a sum of products of the two fibre populations.
The quotient need not be commutative.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- The number of sites of S in the specified fibre. -/
@[expose]
noncomputable def population (π : G →* H) (S : Finset G) (y : H) : ℕ :=
  (S.filter (fun x => π x = y)).card

variable [Fintype G]

theorem population_compl (π : G →* H) (S : Finset G) (y : H) :
    population π S y + population π Sᶜ y = population π univ y := by
  unfold population
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    disjoint_compl_right), ← filter_union, union_compl]

theorem population_equal {π : G →* H} (onto : Function.Surjective π) (y : H) :
    population π univ y = population π univ 1 := by
  obtain ⟨x, rfl⟩ := onto y
  have h := Equiv.sum_comp (Equiv.mulRight x)
    (fun t => if π t = π x then (1 : ℕ) else 0)
  simpa [population, card_filter, -sum_boole] using h.symm

variable [Fintype H]

omit [Fintype G] in
theorem sum_population (π : G →* H) (S : Finset G) :
    ∑ y, population π S y = S.card := by
  simpa only [population, sum_const, smul_eq_mul, mul_one, Nat.cast_id] using
    sum_fiberwise S π (fun _ => (1 : ℕ))

theorem card_quotient {π : G →* H} (onto : Function.Surjective π) :
    Fintype.card G = Fintype.card H * population π univ 1 := by
  have all := sum_population π univ
  simp only [population_equal onto, sum_const, card_univ, smul_eq_mul] at all
  exact all.symm

omit [Fintype G] in
theorem cuts_from (S T : Finset G) (t : G) :
    cuts S T t = ∑ x ∈ S, if x * t ∈ T then 1 else 0 := card_filter _ _

omit [Fintype H] in
private theorem fibre_from (π : G →* H) (T : Finset G) (x : G) (h : H) :
    ∑ t with π t = h, (if x * t ∈ T then 1 else 0) = population π T (π x * h) := by
  have e := Equiv.sum_comp (Equiv.mulLeft x) (fun y : G =>
    if y ∈ T ∧ π y = π x * h then (1 : ℕ) else 0)
  rw [sum_filter]
  refine Eq.trans ?_ (e.trans ?_)
  · apply sum_congr rfl
    intro t _
    by_cases ht : π t = h <;> simp [ht]
  · rw [sum_boole, Nat.cast_id, population]
    apply congrArg Finset.card
    ext y
    simp

/-- Sum the directed incidence counts along all lags above h. -/
theorem fibre_cuts (π : G →* H) (S T : Finset G) (h : H) :
    (∑ t with π t = h, cuts S T t) =
      ∑ y, population π S y * population π T (y * h) := by
  simp only [cuts_from]
  rw [sum_comm]
  simp only [fibre_from]
  rw [← sum_fiberwise S π]
  apply sum_congr rfl
  intro y _
  rw [population, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem kernel_cuts (π : G →* H) (S : Finset G) :
    (∑ t with π t = 1, cross S t) + (∑ y, population π S y ^ 2) =
      population π univ 1 * S.card := by
  have prod := fibre_cuts π S S 1
  simp only [mul_one, ← sq] at prod
  rw [← prod, ← sum_add_distrib]
  simp only [cross_add_overlap, sum_const, smul_eq_mul, population]

end ConductorDescent.Interval
