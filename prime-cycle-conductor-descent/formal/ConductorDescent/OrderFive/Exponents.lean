module

public import ConductorDescent.Statements.Five
public import ConductorDescent.Boundary.Roots

/-!
# The pair of order five

Counting differences of exponents modulo three gives all the right-lag ratio counts.
The relation `1 + ω + ω² = 0` then gives both row sums and the pooled correlation.
-/

public section

namespace ConductorDescent.OrderFive

open Boundary

private abbrev Index := Multiplicative (ZMod 5)

/-- Exponents of the first normalized row. -/
@[expose]
def firstExponents : Fin 5 → ℕ := ![0, 1, 2, 2, 1]

/-- Exponents of the second normalized row. -/
@[expose]
def secondExponents : Fin 5 → ℕ := ![0, 2, 1, 1, 2]

private def residue (e : Fin 5 → ℕ) (x : Index) : Fin 3 :=
  ⟨e x.toAdd % 3, Nat.mod_lt _ (by decide)⟩

private def difference (e : Fin 5 → ℕ) (t x : Index) : Fin 3 :=
  residue e x - residue e (x * t)

private def count (f : Index → Fin 3) (i : Fin 3) : ℕ :=
  (Finset.univ.filter fun x => f x = i).card

private def inventory (n : ℕ) (i : Fin 3) : ℕ := if i = 0 then n else 2 * n

private theorem row_counts :
    ∀ i, count (residue firstExponents) i = inventory 1 i ∧
      count (residue secondExponents) i = inventory 1 i := by
  decide

private theorem lag_counts :
    ∀ t : Index, t ≠ 1 → ∀ i,
      count (difference firstExponents t) i + count (difference secondExponents t) i =
        inventory 2 i := by
  decide

private noncomputable def evaluate (ω : ℂ) (m : Fin 3 → ℕ) : ℂ := ∑ i, (m i : ℂ) * ω ^ i.val

private theorem evaluate_count (ω : ℂ) (f : Index → Fin 3) :
    (∑ x, ω ^ (f x).val) = evaluate ω (count f) := by
  have inside (x : Index) (_ : x ∈ Finset.univ) : f x ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to' inside (fun i => ω ^ i.val)]
  simp [evaluate, count]

private theorem evaluate_add (ω : ℂ) (f g : Fin 3 → ℕ) :
    evaluate ω f + evaluate ω g = evaluate ω (fun i => f i + g i) := by
  simp [evaluate, add_mul, Finset.sum_add_distrib]

private theorem evaluate_inventory {ω : ℂ} (h : IsPrimitiveRoot ω 3) (n : ℕ) :
    evaluate ω (inventory n) = -(n : ℂ) := by
  have relation : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by decide)
  rw [evaluate, Fin.sum_univ_three]
  norm_num [inventory]
  linear_combination 2 * n * relation

private theorem row {ω : ℂ} (h : IsPrimitiveRoot ω 3) (e : Fin 5 → ℕ) :
    IsRow 3 (fiveRow ω e) := fun x => letter_pow (j := e x.toAdd) h.pow_eq_one

private theorem entry {ω : ℂ} (h : IsPrimitiveRoot ω 3) (e : Fin 5 → ℕ) (x : Index) :
    fiveRow ω e x = ω ^ (residue e x).val := by
  change ω ^ (e x.toAdd) = ω ^ (e x.toAdd % 3)
  rw [h.eq_orderOf, pow_mod_orderOf]

private theorem sum_row {ω : ℂ} (h : IsPrimitiveRoot ω 3) (e : Fin 5 → ℕ)
    (c : ∀ i, count (residue e) i = inventory 1 i) : rowSum (fiveRow ω e) = -1 := by
  simp only [rowSum, entry h]
  rw [evaluate_count, funext c, evaluate_inventory h]
  simp

private theorem ratio {ω : ℂ} (h : IsPrimitiveRoot ω 3) (e : Fin 5 → ℕ) (t x : Index) :
    fiveRow ω e x / fiveRow ω e (x * t) = ω ^ (difference e t x).val := by
  rw [entry h, entry h, div_eq_iff (pow_ne_zero _ (h.ne_zero (by decide))), ← pow_add]
  refine Eq.trans ?_ (pow_mod_orderOf _ _)
  rw [← h.eq_orderOf, ← Fin.val_add, difference, sub_add_cancel]

private theorem correlation {ω : ℂ} (h : IsPrimitiveRoot ω 3) (e : Fin 5 → ℕ) (t : Index) :
    autocorrelation (fiveRow ω e) t = evaluate ω (count (difference e t)) := by
  rw [autocorrelation, ← evaluate_count]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_eq_inv (by decide : 3 ≠ 0) (row h e _), ← div_eq_mul_inv, ratio h]

private theorem ratio_count {ω : ℂ} (h : IsPrimitiveRoot ω 3) (e : Fin 5 → ℕ)
    (t : Index) (i : Fin 3) :
    (Finset.univ.filter fun x =>
      fiveRow ω e (x * t) ≠ 0 ∧ fiveRow ω e x / fiveRow ω e (x * t) = ω ^ i.val).card =
      count (difference e t) i := by
  unfold count
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [ratio h]
  constructor
  · exact fun hp => Fin.ext (h.pow_inj (difference e t x).isLt i.isLt hp.2)
  · intro eq
    exact ⟨letter_ne_zero (by decide : 3 ≠ 0) (row h e _), by rw [eq]⟩

/-- Both lists have sum `-1`. At each nonidentity lag the ten ratios consist of two
copies of `1` and four of each nontrivial third root. -/
theorem base_pair {ω : ℂ} (h : IsPrimitiveRoot ω 3) :
    let A := fiveRow ω firstExponents
    let B := fiveRow ω secondExponents
    (A, B) ∈ normalizedPairs 3 (Multiplicative (ZMod 5)) ∧
      ∀ t : Multiplicative (ZMod 5), t ≠ 1 →
        pooledRatioCount A B t 1 = 2 ∧ pooledRatioCount A B t ω = 4 ∧
        pooledRatioCount A B t (ω ^ 2) = 4 := by
  refine ⟨⟨⟨row h firstExponents, row h secondExponents, ?_⟩,
    sum_row h firstExponents (fun i => (row_counts i).1),
    sum_row h secondExponents (fun i => (row_counts i).2)⟩, ?_⟩
  · intro t ht
    rw [correlation h, correlation h, evaluate_add, funext (lag_counts t ht),
      evaluate_inventory h]
    norm_num
  · intro t ht
    have test (i : Fin 3) :
        pooledRatioCount (fiveRow ω firstExponents) (fiveRow ω secondExponents) t (ω ^ i.val) =
          inventory 2 i := by
      unfold pooledRatioCount
      dsimp only
      rw [ratio_count h, ratio_count h, lag_counts t ht]
    exact ⟨by simpa [inventory] using test 0,
      by simpa [inventory] using test 1, test 2⟩

end ConductorDescent.OrderFive

namespace ConductorDescent.Examples

open Boundary

/-- The first row after the phase of exponent one. -/
@[expose]
noncomputable def first : Multiplicative (ZMod 5) → ℂ :=
  phase (root 15) (fiveRow (root 15 ^ 5) OrderFive.firstExponents)

/-- The second row after the phase of exponent two. -/
@[expose]
noncomputable def second : Multiplicative (ZMod 5) → ℂ :=
  phase (root 15 ^ 2) (fiveRow (root 15 ^ 5) OrderFive.secondExponents)

end ConductorDescent.Examples
