module

public import ConductorDescent.Applications.SparseRotate
public import ConductorDescent.Applications.UnequalSolution

/-!
# Linear combinations on the allowed sites

Use one common lag multiplier vector for the two blocks of signs.
Each block also has its own constant coefficient coming from the
mass equation.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

open Triples
open Progression (Coeffs)
open Unequal (entry action action_sum)
open Twin (Signs)

/-- The lag combination and one multiple of a mass equation,
with all fixed sites suppressed. -/
@[expose]
def combine (q : ℕ) (A B : ℕ → ℕ) (L : ℕ → Lanes) (j i : ℕ) :=
  let s := total (fun t => times (L t) (localRow A B t i)) 28
  let m := DigitCheck.mask q ^^^ (A i ||| B i)
  retain m (plus s (L j))

/-- Set a sign to one wherever the coefficient vanishes by construction. -/
@[expose]
def extend (A B : Part) (u : Coeffs) (i : ZMod 29) : ZMod 5 :=
  if i ∈ (A ∪ B)ᶜ then u i else 1

variable {q p i : ℕ} {A B : ℕ → ℕ} {u : Coeffs}

theorem sign (h : Signs (read A p ∪ read B p)ᶜ u) (i : ZMod 29) :
    extend (read A p) (read B p) u i = 1 ∨ extend (read A p) (read B p) u i = -1 := by
  unfold extend
  split
  · exact h.sign i (by assumption)
  exact .inl rfl

private theorem selected (hp : p < q) (hi : i < 29) :
    ((DigitCheck.mask q ^^^ (A i ||| B i)).testBit p = true) ↔
      (i : ZMod 29) ∈ (read A p ∪ read B p)ᶜ := by
  simp [Nat.testBit_xor, Nat.testBit_or, mask_bit hp, mem_read,
    ZMod.val_natCast_of_lt hi]

private theorem term (hp : p < q) (hi : i < 29) (h : Signs (read A p ∪ read B p)ᶜ u)
    (L : ℕ → Lanes) (j : ℕ) :
    (combine q A B L j i).atBit p * extend (read A p) (read B p) u i =
      (∑ t ∈ Finset.range 28, (L t).atBit p *
        (entry (read A p) (read B p) (t + 1 : ℕ) i * u i)) + (L j).atBit p * u i := by
  simp only [combine, at_retain, selected hp hi, extend]
  split
  · rw [at_plus, at_total, add_mul, Finset.sum_mul]
    apply congrArg (· + (L j).atBit p * u i)
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [at_times, local_bit (Finset.mem_range.mp ht), mul_assoc]
  rename_i hx
  simp only [h.outside _ hx, mul_zero, Finset.sum_const_zero, zero_add, zero_mul]

theorem contribution (hp : p < q) (h : Signs (read A p ∪ read B p)ᶜ u)
    (L : ℕ → Lanes) (j : ℕ) :
    (∑ i ∈ Finset.range 29, (combine q A B L j i).atBit p *
      extend (read A p) (read B p) u i) =
      (∑ t ∈ Finset.range 28, (L t).atBit p *
        action (read A p) (read B p) u (t + 1 : ℕ)) + (L j).atBit p * ∑ i, u i := by
  refine (Finset.sum_congr rfl (fun i hi => term hp (Finset.mem_range.mp hi) h L j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.mul_sum, OddCatalog.sum_sites, ZMod.natCast_zmod_val, action_sum]

end ConductorDescent.SparseRows
