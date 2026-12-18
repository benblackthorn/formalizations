module

public import ConductorDescent.Applications.ArcSites
public import ConductorDescent.Applications.PentagonProduct

/-!
# Even-column correlation in the bank

At a fixed difference multiply the twenty-five pairs of
three-bit fields. Eleven places suffice for the sum. Later
comparisons read only the low three places.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Each product is read in six places. -/
@[expose]
def products (x : Bits) (d j : ℕ) :=
  times 3 (site x 0 j) (site x 0 ((25+j-d)%25)) 3

/-- Autocorrelation of the first column. -/
@[expose]
def line (x : Bits) (d : ℕ) :=
  linearForm 6 (products x d) (fun _ => 1) 25

variable {i : ℕ}

private theorem terms (x : Bits) (i : ℕ) (d j : Digit 5) :
    value (products x d.val j.val) 6 i = row x i 0 j * row x i 0 (j-d) := by
  have he : (j-d).val = (25+j.val-d.val)%25 :=
    (by decide +kernel : ∀ u v : Digit 5, (u-v).val = (25+u.val-v.val)%25) j d
  rw [products, ← he, read_times _ _ _ (by decide), ← site_val x i 0 j,
    ← site_val x i 0 (j-d)]
  rfl

private theorem short (f : ℕ → Bits) (i : ℕ) :
    (∑ j ∈ Finset.range 25, value (f j) 6 i * 1) < 2^11 := by
  have hb : (∑ j ∈ Finset.range 25, value (f j) 6 i) ≤ ∑ _ ∈ Finset.range 25, (63 : ℕ) := by
    exact Finset.sum_le_sum fun _ _ => Nat.le_of_lt_succ (read_lt _ 6 _)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hb
  simp only [mul_one]
  omega

theorem read_line (hi : i < width) (x : Bits) (d : Digit 5) :
    (value (line x d.val) 11 i : ℤ) =
      corr (fun j => row x i 0 j) (fun j => row x i 0 j) d := by
  rw [line, read_linearForm hi (by decide) _ _ (fun _ _ => by decide) (short _ _),
    Nat.cast_sum, corr, cyclic_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := terms x i d j
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at h
  rw [mul_one, h, Nat.cast_mul]

end ConductorDescent.Pentagon.Parity
