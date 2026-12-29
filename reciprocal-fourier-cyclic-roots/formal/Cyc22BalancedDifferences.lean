module

public import Cyc22BalancedRecenter

/-!
# The finite difference kills degree n in at most n+1 steps
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Work about an arbitrary center so the tenth degree separates one
entry. k runs strictly below n, including the empty case n=0. -/
private theorem lower_terms (n : ℕ) (i y : F) :
    (i+(-1)-y)^n = (i-y)^n +
      ∑ k ∈ Finset.range n, (i-y)^k * (-1)^(n-k) * (n.choose k : F) := by
  rw [show i+(-1)-y=i-y+(-1) by ring, add_pow, Finset.sum_range_succ,
    Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, add_comm]

private theorem slide_difference {f g : Tab} (v : Step f g) (x y : F) (n : ℕ) :
    (∑ i : F, (i-y)^n * (f x i : F)) =
    ∑ i : F, ((i+(-1)-y)^n - (i-y)^n) * (g x i : F) := by
  have left : (∑ i : F, (i-y)^n * (g x (i+1) : F)) =
      ∑ i : F, (i+(-1)-y)^n * (g x i : F) := by
    have hh := slide (fun i => (i-y)^n * (g x (i+1) : F)) (-1)
    simpa only [add_assoc, neg_add_cancel, add_zero] using hh.symm
  simp only [← v x, Int.cast_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, left]

/-- If there is no successful primitive, the modular moments of every
seed vanish: order n consumes at most n+1 successive primitives. -/
theorem seed_vanish {c : Cut} (no : ¬ ∃ u : Tab, Lift c u) (n : ℕ) :
    ∀ {f : Tab}, Seed c f → ∀ x y : F, ∑ i : F, (i-y)^n * (f x i : F) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf x y
    obtain ⟨g,hg,v⟩ := hf.again no
    rw [slide_difference v x y n]
    simp only [lower_terms, add_sub_cancel_left, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    have he := ih k (Finset.mem_range.mp hk) hg x y
    calc
      _ = (∑ i : F, (i-y)^k * (g x i : F)) * (-1)^(n-k) * (n.choose k : F) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [he,zero_mul,zero_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
