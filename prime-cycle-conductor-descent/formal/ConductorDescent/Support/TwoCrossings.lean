module

public import ConductorDescent.Statements.TwoConsequences
import ConductorDescent.ShortSums.Bags
import ConductorDescent.Boundary.Cosets

/-!
# Cancellation of the two crossings at a single right lag
-/

public section

namespace ConductorDescent

open Boundary Finset
open scoped Classical

universe u

variable {G : Type u} {k r : ℕ} {η : ℂ} {F U : G → ℂ}

theorem SeparateBlocks.swap (h : SeparateBlocks r F U) : SeparateBlocks r U F := by
  intro x
  rcases h x with ⟨hf, hu⟩ | ⟨hf, hu⟩
  · exact Or.inr ⟨hu, hf⟩
  · exact Or.inl ⟨hu, hf⟩

theorem SeparateBlocks.row (h : SeparateBlocks r F U) (dv : r ∣ k) (hη : η ∈ roots k) :
    IsRow k (fun x => F x + η * U x) := by
  intro x
  change (F x + η * U x) ^ k = 1
  rcases h x with ⟨hf, hu⟩ | ⟨hf, hu⟩
  · rw [hu, mul_zero, add_zero]
    exact letter_of_dvd dv hf
  · rw [hf, zero_add, mul_pow, hη, letter_of_dvd dv hu, mul_one]

private theorem inverse_distinct (ko : Odd k) (hη : η ∈ roots k) (ne : η ^ r ≠ 1) :
    (η ^ r)⁻¹ ≠ η ^ r := by
  intro he
  have nz := pow_ne_zero r (letter_ne_zero ko.pos.ne' hη)
  have sq : (η ^ r) ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (η ^ r * ·) he.symm).trans (mul_inv_cancel₀ nz)
  have neg := (sq_eq_one_iff.mp sq).resolve_left ne
  have h : (η ^ r) ^ k = 1 := letter_pow hη
  rw [neg, ko.neg_pow, one_pow] at h
  norm_num at h

variable [Group G] [Fintype G]

private theorem part (ko : Odd k) (dv : r ∣ k) (hη : η ∈ roots k) (ne : η ^ r ≠ 1)
    (h : SeparateBlocks r F U) (t : G) :
    (cosetPart r (fun x => F x + η * U x) t (η ^ r)).sum = η * blockCrossing F U t := by
  let A (x : G) := F x + η * U x
  have a := h.row dv hη
  have rev := inverse_distinct ko hη ne
  have nz := pow_ne_zero r (letter_ne_zero ko.pos.ne' hη)
  rw [blockCrossing, Finset.mul_sum]
  have form (x : G) : A x ^ r = 1 ∨ A x ^ r = η ^ r := by
    rcases h x with ⟨hf, hu⟩ | ⟨hf, hu⟩
    · left
      unfold A; rw [hu, mul_zero, add_zero, hf]
    · right
      unfold A; rw [hf, zero_add, mul_pow, hu, mul_one]
  have formula : (cosetPart r A t (η ^ r)).sum =
      ∑ x, if (A x * star (A (x * t))) ^ r = η ^ r then A x * star (A (x * t)) else 0 := by
    simp only [cosetPart, products, rowBag, Multiset.filter_map, Function.comp_def]
    rw [← Finset.sum_filter]
    rfl
  rw [formula]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [product_power ko.pos.ne' (a (x * t))]
  rcases h x with ⟨hx, ux⟩ | ⟨fx, hx⟩
  · have ex : A x ^ r = 1 := by unfold A; rw [ux, mul_zero, add_zero, hx]
    rw [ex, ux, zero_mul, mul_zero]
    rcases form (x * t) with e | e
    · rw [e, div_one, ite_eq_right ne.symm]
    · rw [e, one_div, ite_eq_right rev]
  have ex : A x ^ r = η ^ r := by unfold A; rw [fx, zero_add, mul_pow, hx, mul_one]
  rw [ex]
  rcases h (x * t) with ⟨hy, uy⟩ | ⟨fy, hy⟩
  · have ey : A (x * t) ^ r = 1 := by unfold A; rw [uy, mul_zero, add_zero, hy]
    rw [ey, div_one, ite_eq_left rfl]
    unfold A
    rw [fx, uy, zero_add, mul_zero, add_zero, mul_assoc]
  have ey : A (x * t) ^ r = η ^ r := by unfold A; rw [fy, zero_add, mul_pow, hy, mul_one]
  rw [ey, div_self nz, ite_eq_right ne.symm, fy, star_zero, mul_zero, mul_zero]

private theorem rev_crossing (t : G) :
    blockCrossing U F t = star (blockCrossing F U t⁻¹) := by
  rw [blockCrossing, blockCrossing, star_sum]
  conv => rhs; rw [← Equiv.sum_comp (Equiv.mulRight t)]
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right, star_mul, star_star]

private theorem identity_crossing (h : SeparateBlocks r F U) : blockCrossing F U 1 = 0 := by
  refine sum_eq_zero fun x _ => ?_
  rw [mul_one]
  rcases h x with h | h
  · rw [h.2, zero_mul]
  · rw [h.1, star_zero, mul_zero]

private theorem opposite_part (ko : Odd k) (dv : r ∣ k) (hη : η ∈ roots k) (ne : η ^ r ≠ 1)
    (h : SeparateBlocks r F U) (t : G) :
    (cosetPart r (fun x => F x + η⁻¹ * U x) t (η ^ r)).sum =
      η * star (blockCrossing F U t⁻¹) := by
  let B := fun x => F x + η⁻¹ * U x
  have nz := letter_ne_zero ko.pos.ne' hη
  have eq (x : G) : U x + η * F x = η * B x := by
    unfold B
    rw [mul_add, mul_inv_cancel_left₀ nz, add_comm]
  have prod : products t B = products t (fun x => U x + η * F x) := by
    unfold products rowBag
    refine Multiset.map_congr rfl fun x _ => ?_
    dsimp only
    rw [eq, eq, star_mul, star_eq_inv ko.pos.ne' hη]
    calc
      _ = (η * η⁻¹) * (B x * star (B (x * t))) := by rw [mul_inv_cancel₀ nz, one_mul]
      _ = _ := by ac_rfl
  rw [← rev_crossing, ← part ko dv hη ne h.swap, cosetPart, cosetPart, ← prod]

theorem two_crossings :
  ∀ (G : Type u) [Group G] [Fintype G], ∀ k r : ℕ, 1 < k → Odd k → r.Prime → r ∣ k →
    ∀ (η : ℂ), η ∈ roots k → η ^ r ≠ 1 → ∀ F U L V : G → ℂ,
      SeparateBlocks r F U → SeparateBlocks r L V →
      ∀ (opposite : Bool) (t : G),
        let A := fun x => F x + η * U x
        let B := fun x => L x + (if opposite then η⁻¹ else η) * V x
        (t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t)) →
          blockCrossing F U t +
            (if opposite then star (blockCrossing L V t⁻¹) else blockCrossing L V t) = 0 := by
  intro G gr en k r _ ko rp dv η hη ne F U L V f g o t A B split
  by_cases ht : t = 1
  · subst t
    rw [identity_crossing f, inv_one, identity_crossing g, star_zero, ite_self, add_zero]
  have hb : IsRow k B := by
    apply g.row dv
    split
    · exact inv_pow η k |>.trans (by rw [hη, inv_one])
    · exact hη
  have four := ShortSums.four_of_split rp (f.row dv hη) hb (split ht)
  have zero := (coset_lag rp four ne).1
  rw [part ko dv hη ne f] at zero
  apply mul_left_cancel₀ (letter_ne_zero ko.pos.ne' hη)
  rw [mul_add, mul_zero]
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← part ko dv hη ne g]
    exact zero
  · simp only [↓reduceIte]
    rw [← opposite_part ko dv hη ne g]
    exact zero

theorem two_crossings_statement : TwoCrossings.{u} := two_crossings

end ConductorDescent
