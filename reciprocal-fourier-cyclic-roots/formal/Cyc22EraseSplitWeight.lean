module

public import Cyc22EraseSplitLead

public section

/- Disjoint bits. Measure all moments at once with integer
   coefficients, keeping the shorter output bit negative. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

/-- Sign function negative precisely on the selected set. -/
@[expose] def sign (N : Finset F) (j : F) : ℤ := if j ∈ N then -1 else 1
/-- Signed sum of function values over the residue field. -/
@[expose] def price (N : Finset F) (f : F → F) : F := ∑ j : F, (sign N j : F) * f j
/-- Signed sum with the chosen function value subtracted. -/
@[expose] def deviation (N : Finset F) (u : F) (f : F → F) := price N f - f u

theorem price_parts (N : Finset F) (f : F → F) :
    price N f = (∑ j : F, f j) - 2 * ∑ j ∈ N, f j := by
  have trim : (∑ j : F, if j ∈ N then f j else 0) = ∑ j ∈ N, f j := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun j : F => j ∈ N) = N := by ext; simp
    rw [e]
  rw [← trim,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ N <;> simp [sign,h]; ring

theorem price_linear (N : Finset F) : LinearPrice (price N) := by
  intro a b f g
  unfold price
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem deviation_linear (N : Finset F) (u : F) : LinearPrice (deviation N u) := by
  intro a b f g
  unfold deviation
  rw [price_linear N a b f g]
  ring

theorem price_constant {N : Finset F} (n₅ : N.card = 5) (c : F) :
    price N (fun _ => c) = c := by
  rw [price_parts]
  simp only [Finset.sum_const,Finset.card_univ,
    show Fintype.card F = 11 from ZMod.card 11,n₅,nsmul_eq_mul]
  have e : ((11:ℕ):F) - 2*((5:ℕ):F) = 1 := by decide
  calc
    _ = (((11:ℕ):F) - 2*((5:ℕ):F)) * c := by ring
    _ = c := by rw [e,one_mul]

theorem price_add (N : Finset F) (f g : F → F) :
    price N (fun j => f j + g j) = price N f + price N g := by
  simpa using price_linear N 1 1 f g

/-- Signed power moment on two copies of the residue field. -/
@[expose] def productMoment (N : Finset F) (k : ℕ) (a b : F) :=
  price N (fun i => price N (fun j => (a*j+b*i)^k))

private theorem price_shift {N : Finset F} {u : F} {k : ℕ}
    (low : Lower (deviation N u) k) (a b : F) :
    price N (fun t => (a*t+b)^k) = a^k * delta (deviation N u) k + (a*u+b)^k :=
  sub_eq_iff_eq_add.mp (leading (deviation_linear N u) a b k low)

theorem product_expand {N : Finset F} (n₅ : N.card = 5) {u : F} {k : ℕ}
    (low : Lower (deviation N u) k) (a b : F) :
    productMoment N k a b = delta (deviation N u) k * (a^k+b^k) + ((a+b)*u)^k := by
  calc
    _ = price N (fun i => a^k * delta (deviation N u) k + (b*i+a*u)^k) := by
      unfold productMoment
      apply congrArg (price N)
      funext i
      rw [price_shift low a (b*i),add_comm (a*u)]
    _ = _ := by
      rw [price_add N (fun _ => a^k * delta (deviation N u) k)
        (fun i => (b*i+a*u)^k),price_constant n₅,price_shift low b (a*u)]
      ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
