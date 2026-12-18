module

public import ConductorDescent.NineMotion.Middle.Selection

/-!
# The interval test as a scalar inequality

The bit of an unresolved interval is set exactly when its
available value meets the demand of the skew terms. The
largest intermediate value is well within 48 signed bits.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Finset Lanes Search

variable {z : Packet} {r i a j : ℕ}

/-- The test threshold from the skew key and the fourteen multipliers. -/
@[expose] def demand (z : Packet) (r : ℕ) : ℤ :=
  ∑ j ∈ range 14, force z r j * (due (keyAt z r) j - 10120)

/-- The upper estimate from the chosen digit bounds and their signed coefficients. -/
@[expose] def capacity (z : Packet) (a r : ℕ) : ℤ :=
  constant (bias z r) + ∑ i ∈ range 14, price z r i * extremum z a r i

private theorem due_fits (z : Packet) (hj : j < 14) :
    room (rows z) width (fun r => due (keyAt z r) j - 10120) := by
  intro i _
  have := due_range (keyAt z i) hj
  dsimp only [width]
  omega

private theorem cost_word (z : Packet) (hj : j < 14) :
    scale (rows z) width
      (Scan.costs (rows z) width (keys z) j - 10120*stripe (rows z) width) (factor z j) 9 =
    word (rows z) width (fun r => force z r j * (due (keyAt z r) j - 10120)) := by
  have hf : fits (rows z) 9 (fun r => force z r j) := fun r _ => force_bound z r j
  have ha : factor z j = (word (rows z) width (fun r => force z r j)).toNat := by
    rw [← factor_word,Int.toNat_natCast]
  rw [Scan.costs_word (by decide) _ hj,stripe_word _ (by decide),times,minus,ha]
  simp only [mul_one]
  change scale _ _ (word _ _ (fun r => due (keyAt z r) j - 10120)) _ _ = _
  rw [scale_word (by decide) (due_fits z hj) hf (by decide)]
  exact word_congr fun _ _ => mul_comm _ _

theorem demanded_word (z : Packet) :
    demanded z = word (rows z) width (demand z) := by
  rw [demanded,addUp_sum,sum_congr rfl (fun _ hj => cost_word z (mem_range.mp hj)),total]
  rfl

private theorem upper_price (hn : 0 < rows z) (ha : a < limit) (hi : i < 14) :
    scale (rows z) width (rateColumn z i)
      (Scan.sizes (rows z) width (keys z) i + 2*pick z a i).toNat 5 =
    word (rows z) width (fun r => price z r i * extremum z a r i) := by
  have h : fits (rows z) 5 (fun r => extremum z a r i) := fun r _ =>
    ⟨(extremum_bound z a r i).1,(extremum_bound z a r i).2.trans_lt (by decide)⟩
  rw [price_word,extremum_word hn ha hi,scale_word (by decide) (price_fits z hi) h (by decide)]

theorem available_word (hn : 0 < rows z) (ha : a < limit) :
    available z a = word (rows z) width (capacity z a) := by
  rw [available,free_word,addUp_sum,
    sum_congr rfl (fun _ hi => upper_price hn ha (mem_range.mp hi)),total,plus]
  rfl

private theorem spare (z : Packet) (a : ℕ) :
    room (rows z) width (fun r => capacity z a r - demand z r) := by
  intro r _
  have hc : -2040000000 ≤ constant (bias z r) ∧ constant (bias z r) ≤ 2040000000 := by
    have := bias_bound z r
    rw [constant]
    split <;> omega
  have hd : -980000000 ≤ demand z r ∧ demand z r ≤ 980000000 := by
    refine full14 (a := -70000000) (b := 70000000) fun j hj => ?_
    have hf := force_bound z r j
    have hx := due_range (keyAt z r) hj
    have hu : |due (keyAt z r) j - 10120| ≤ 120000 := by rw [abs_le]; omega
    have := mul_le_mul hf.2.le hu (abs_nonneg _) (by decide)
    rw [← abs_of_nonneg hf.1,← abs_mul,abs_le] at this
    omega
  have hb := full14 (a := -1300000000) (b := 1300000000)
    (f := fun i => price z r i * extremum z a r i) (by
      intro i hi
      have hp := abs_le.mpr (price_bound z r hi)
      have he := extremum_bound z a r i
      have := mul_le_mul hp he.2 he.1 (by decide)
      rw [← abs_of_nonneg he.1,← abs_mul,abs_le] at this
      omega)
  dsimp only [width,capacity]
  omega

theorem pending_bit (ha : a < limit) (hr : r < rows z) :
    (pending z a).testBit (r*width) = true ↔ demand z r ≤ capacity z a r := by
  rw [pending,available_word (by omega) ha,demanded_word,minus,
    check_bit (by decide) (spare z a) hr,sub_nonneg]

end ConductorDescent.NineMotion.Middle.Panel
