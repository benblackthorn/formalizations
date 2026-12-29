module

public import RFT21PrimeSpecialize

public section

/- Keep the complex nodes and row order fixed during cancellation.
   At the i-th step only nodes to the right are divided by a difference. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open Polynomial
open scoped Classical

variable {k : ℕ}

/-- Weighted moment of the Newton polynomials evaluated at the selected root. -/
@[expose] def moment (ζ : ℂ) (a b : Fin k → ℕ) (v : Fin k → ℂ) (i j : ℕ) : ℂ :=
  ∑ s, aeval ζ (H (nodes b) (a s) i (nodes b j)) * v s

theorem advance (ζ : ℂ) (a b : Fin k → ℕ) (v : Fin k → ℂ) (i j : ℕ) :
    (aeval ζ (nodes b j) - aeval ζ (nodes b i)) * moment ζ a b v (i+1) j =
      moment ζ a b v i j - moment ζ a b v i i := by
  unfold moment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_assoc,← map_sub,← map_mul,divide,map_sub,sub_mul]

theorem down (ζ : ℂ) (a b : Fin k → ℕ) (v : Fin k → ℂ)
    (hn : Function.Injective (fun i => ζ^(b i)))
    (hv : ∀ j, (∑ s, ζ^(a s * b j) * v s) = 0)
    (i : ℕ) (j : Fin k) (h : i ≤ j.val) : moment ζ a b v i j.val = 0 := by
  induction i generalizing j with
  | zero =>
    unfold moment
    rw [← hv j]
    apply Finset.sum_congr rfl
    intro s _
    rw [first,map_pow,node_power,← pow_mul,Nat.mul_comm]
  | succ i ih =>
    let l : Fin k := ⟨i,by omega⟩
    have diff : aeval ζ (nodes b j.val) - aeval ζ (nodes b i) ≠ 0 := by
      change aeval ζ (nodes b j.val) - aeval ζ (nodes b l.val) ≠ 0
      rw [node_power,node_power]
      apply sub_ne_zero.mpr
      intro e
      have eq : j.val = i := congrArg Fin.val (hn e)
      omega
    have t := advance ζ a b v i j.val
    have li : moment ζ a b v i i = 0 := ih l le_rfl
    rw [ih j (by omega),li,sub_self] at t
    exact (mul_eq_zero.mp t).resolve_left diff

theorem square_zero {p : ℕ} [Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (a b : Fin k → ℕ) (ha : Function.Injective a) (small : ∀ j, a j < p)
    (hn : Function.Injective (fun i => ζ^(b i)))
    (v : Fin k → ℂ) (hv : ∀ j, (∑ s, ζ^(a s * b j) * v s) = 0) :
    v = 0 := by
  let M := (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).mapMatrix (newton a b)
  have inj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr
      (isUnit_iff_ne_zero.mpr (divided_det hζ a b ha small)))
  apply inj
  funext j
  change (∑ s, M j s * v s) = ∑ s, M j s * (0 : ℂ)
  simp only [mul_zero,Finset.sum_const_zero]
  exact down ζ a b v hn hv j.val j le_rfl

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
