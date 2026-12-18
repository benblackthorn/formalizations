module

public import ConductorDescent.Interval.TriangleLists
public import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.Realization

/-!
# Counting the internal products over all lags

For a fixed site x and a cube root of unity z, the number of partners
giving product z is the multiplicity of A x / z in the row. In the
completed row these multiplicities agree for all three values of z.
Removing the identity lag and inserting the corrections restores
the same total for all three cube roots.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

open scoped Classical

universe w

variable {G : Type w} [Group G] [Fintype G]
variable {k : ℕ} {A : G → ℂ} {z : ℂ}

omit [Group G] in
theorem balanced_row (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8)
    (ha : IsRow k A) (sum : rowSum A = -1) :
    Balanced (1 ::ₘ rowBag A) := by
  obtain ⟨a, b, eq⟩ := inventory ko dv n ha sum
  have nz (u : ℂ) (hit : u ∈ rowBag A) : u ≠ 0 :=
    letter_ne_zero ko.pos.ne' (letters_rowBag A ha u hit)
  have pa := nz a (by rw [eq, triangle a]; simp)
  have pb := nz b (by rw [eq, triangle b]; simp)
  have h := (balanced_triangle (one_ne_zero : (1 : ℂ) ≠ 0)).add
    ((balanced_triangle pa).add (balanced_triangle pb))
  rw [eq]
  simpa only [triangle 1, one_mul, Multiset.cons_add, zero_add] using h

/-- Number of occurrences on the two rows plus both corrections. -/
theorem lag_count (A B : G → ℂ) (t : G) (u : ℂ) :
    (rowBag (correctedList A B t)).count u =
      ((products t A).count u + (if u = 1 then 1 else 0)) +
      ((products t B).count u + (if u = 1 then 1 else 0)) := by
  simp only [products, count_rowBag, occurrences, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, eq_comm (a := (1 : ℂ))]
  exact congrArg₂ (· + ·) (add_comm _ _) (add_comm _ _)

private theorem fixed_site (hk : k ≠ 0) (ha : IsRow k A) (nz : z ≠ 0) (x : G) :
    (∑ t, if A x * star (A (x * t)) = z then 1 else 0) = (rowBag A).count (A x / z) := by
  have eq (t : G) :
      A x * star (A (x * t)) = z ↔ A (x * t) = A x / z := by
    rw [star_eq_inv hk (ha _), ← div_eq_mul_inv, div_eq_iff (letter_ne_zero hk (ha _)),
      eq_div_iff nz, mul_comm z, eq_comm]
  rw [count_rowBag, occurrences, Finset.card_filter]
  simp only [eq]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if A y = A x / z then 1 else (0 : ℕ))

private theorem across_all (hk : k ≠ 0) (ha : IsRow k A)
    (bal : Balanced (1 ::ₘ rowBag A)) (hz : z ^ 3 = 1) :
    (∑ t, (products t A).count z) + (rowBag A).count z =
      (∑ t, (products t A).count 1) + (rowBag A).count 1 := by
  have nz : z ≠ 0 := letter_ne_zero (by decide : 3 ≠ 0) hz
  have total (u : ℂ) (hu : u ≠ 0) :
      (∑ t, (products t A).count u) + (rowBag A).count u =
      ∑ x, (1 ::ₘ rowBag A).count (A x / u) := by
    simp only [products, count_rowBag, occurrences, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [fixed_site hk ha hu, ← Finset.sum_add_distrib, Multiset.count_cons,
      div_eq_one_iff_eq hu]
  rw [total z nz, total 1 one_ne_zero]
  exact Finset.sum_congr rfl fun i _ => bal _ _ (by rw [div_pow, hz, div_one, div_one])

private theorem at_identity (n : Fintype.card G = 8) (hk : k ≠ 0) (ha : IsRow k A) (u : ℂ) :
    (products 1 A).count u = if u = 1 then 8 else 0 := by
  have eq (x) : A x * star (A (x * 1)) = 1 := by
    rw [mul_one, star_eq_inv hk (ha _), mul_inv_cancel₀ (letter_ne_zero hk (ha _))]
  simp only [products, count_rowBag, occurrences, Finset.card_filter, eq]
  by_cases hu : u = 1
  · simp [hu, n]
  · simp [hu, Ne.symm hu]

private theorem corrected_total (n : Fintype.card G = 8) (hk : k ≠ 0) (ha : IsRow k A)
    (bal : Balanced (1 ::ₘ rowBag A)) (hz : z ^ 3 = 1) :
    ∑ t ∈ Finset.univ.erase (1 : G),
      ((products t A).count z + if z = 1 then 1 else 0) =
    ∑ t ∈ Finset.univ.erase (1 : G), ((products t A).count 1 + 1) := by
  have eq := across_all hk ha bal hz
  have letters := bal z 1 (hz.trans (one_pow 3).symm)
  simp only [Multiset.count_cons] at letters
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ 1),
    ← Finset.sum_erase_add Finset.univ (fun t => (products t A).count 1) (Finset.mem_univ 1),
    at_identity n hk ha, at_identity n hk ha] at eq
  have size : (Finset.univ.erase (1 : G)).card = 7 := by
    simp [Finset.card_erase_of_mem, n]
  simp only [Finset.sum_add_distrib, Finset.sum_const, size, smul_eq_mul]
  by_cases h : z = 1 <;> simp [h] at *
  omega

/-- Counts at each cubic letter agree in the union of the corrected
lists over the seven nonidentity lags. -/
theorem total (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8) {P : (G → ℂ) × (G → ℂ)}
    (h : P ∈ normalizedPairs k G) (hz : z ^ 3 = 1) :
    ∑ t ∈ Finset.univ.erase (1 : G), (rowBag (correctedList P.1 P.2 t)).count z =
    ∑ t ∈ Finset.univ.erase (1 : G), (rowBag (correctedList P.1 P.2 t)).count 1 := by
  have u := corrected_total n ko.pos.ne' h.1.1 (balanced_row ko dv n h.1.1 h.2.1) hz
  have v := corrected_total n ko.pos.ne' h.1.2.1 (balanced_row ko dv n h.1.2.1 h.2.2) hz
  simp only [lag_count, ite_true, Finset.sum_add_distrib]
  simpa only [Finset.sum_add_distrib] using congrArg₂ (· + ·) u v

end ConductorDescent.Interval.Triangles
