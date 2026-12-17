module

public import PSSignData
public import PSGridCountData
import PSRare

/-! Counting independent grids with a fixed mask and a recorded correction table. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n D R S e q : ℕ}

private abbrev GridRecord (n R S : ℕ) :=
  (Fin R → V n) × (Fin S → V n) × (Fin R × Fin S → F)

private def RecordExcess (e : ℕ) (g : V n → V n → F) (p : GridRecord n R S)
    (f : Coeff n D) : Prop :=
  let (X, Y, c) := p
  ((R * S : ℕ) : ℝ) / 2 ^ e <
    ∑ z : Fin R × Fin S, bitSign (eval f (X z.1 + Y z.2) + g (X z.1) (Y z.2) + c z)

/-- Every assignment of bits to the cells extends to the cube, so the sums are distinct. -/
private theorem grid_cells {X : Fin R → V n} {Y : Fin S → V n}
    (hind : GridIndependent D X Y) : R * S ≤ 2 ^ n := by
  have inj : Function.Injective (fun z : Fin R × Fin S => X z.1 + Y z.2) := by
    apply (Function.surjective_comp_right_iff_injective (γ := F)).mp
    intro table
    obtain ⟨f, hf⟩ := hind table
    exact ⟨eval f, hf⟩
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Finset.card_univ, cube_size] at h
  exact h

/-- Translate a fixed polynomial by an interpolant of a uniform binary table.
The background polynomial, mask and correction then give fixed signs. -/
private theorem rare_record (tail : SignTail) (g : V n → V n → F) (p : GridRecord n R S)
    (hind : GridIndependent D p.1 p.2.1) (cost : (q + 1) * 2 ^ (2 * e + 4) ≤ R * S) :
    Rare (RecordExcess (D := D) e g p) q := by
  rcases p with ⟨X, Y, c⟩
  change GridIndependent D X Y at hind
  choose lift hlift using hind
  -- Use the same enumeration of binary tables as in SignTail.
  let : DecidableEq (Fin R × Fin S) := fun i j => propDecidable (i = j)
  apply rare_translate lift
  intro f
  let σ (z : Fin R × Fin S) := eval f (X z.1 + Y z.2) + g (X z.1) (Y z.2) + c z
  have cells : Fintype.card (Fin R × Fin S) ≤ R * S := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine rare_of_imp (tail _ (R * S) e q cells cost σ) ?_ le_rfl
  intro x hx
  have add (v : V n) : eval (f + lift x) v = eval f v + eval (lift x) v := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have sign (z : Fin R × Fin S) :
      eval (f + lift x) (X z.1 + Y z.2) + g (X z.1) (Y z.2) + c z = σ z + x z := by
    have value : eval (lift x) (X z.1 + Y z.2) = x z := congrFun (hlift x) z
    rw [add, value, add_right_comm _ (x z), add_right_comm _ (x z)]
  apply lt_of_lt_of_le _ (le_abs_self _)
  simpa only [RecordExcess, sign] using hx

/-- For each fixed mask, count the independent records at each pair of ranks and lengths.
Each of the four indices uses at most two bits per ambient coordinate. -/
theorem grid_count : SignTail → GridRecordBound → GridCount := by
  intro tail records n D k e t hn g
  choose C hcard hcover using records n k
  let tests (a b R S : ℕ) := (C a b R S).filter fun p =>
    GridIndependent D p.1 p.2.1 ∧ GridCost n k a b R S e t
  let event (a b R S : ℕ) (f : Coeff n D) :=
    ∃ p : ↥(tests a b R S), RecordExcess e g p.val f
  have bound (a b R S : ℕ) : Rare (event a b R S) (8 * n + t) := by
    refine rare_exists (k := gridBits n k a b R S + (8 * n + t)) ?_ ?_
    · intro p
      obtain ⟨_, hind, hcost⟩ := Finset.mem_filter.mp p.property
      apply rare_record tail g p.val hind
      rw [← Nat.add_assoc (gridBits n k a b R S)]
      exact hcost
    · rw [Fintype.card_coe, Nat.pow_add 2 (gridBits n k a b R S)]
      refine Nat.mul_le_mul_right _ (le_trans ?_ (hcard a b R S))
      exact Finset.card_filter_le _ _
  let I := Fin (2 ^ (2 * n))
  refine rare_cover (fun i : I × I × I × I => event i.1 i.2.1 i.2.2.1 i.2.2.2)
    (k := 8 * n + t) ?_ (fun _ => bound _ _ _ _) ?_
  · rintro f ⟨R, S, X, Y, L, U, W, r, s, hind, hcost, hmean⟩
    have pos : 0 < R * S :=
      (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))).trans_le hcost
    have upper : 2 ^ n < 2 ^ (2 * n) := pow_lt_pow_right₀ (by decide) (by omega)
    have rank (A : Set (V n)) : spanDim A < 2 ^ (2 * n) := by
      refine lt_of_le_of_lt ?_ (Nat.lt_two_pow_self.trans upper)
      simpa only [spanDim, V, Module.finrank_pi, Fintype.card_fin] using
        (Submodule.span F A).finrank_le
    have cells := (grid_cells hind).trans_lt upper
    have hR := (Nat.le_of_dvd pos (dvd_mul_right R S)).trans_lt cells
    have hS := (Nat.le_of_dvd pos (dvd_mul_left S R)).trans_lt cells
    have mem := hcover _ _ R S X Y rfl rfl L U W r s
    refine ⟨(⟨_, rank (Set.range X)⟩, ⟨_, rank (Set.range Y)⟩, ⟨R, hR⟩, ⟨S, hS⟩),
      ⟨_, Finset.mem_filter.mpr ⟨mem, hind, hcost⟩⟩, ?_⟩
    have den : 0 < (R : ℝ) * S := by exact_mod_cast pos
    rw [lt_div_iff₀ den, one_div_mul_eq_div] at hmean
    simpa only [RecordExcess, Nat.cast_mul, Fintype.sum_prod_type, add_assoc, add_left_comm,
      add_comm] using hmean
  · simp only [I, Fintype.card_prod, Fintype.card_fin, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end PolynomialSums
