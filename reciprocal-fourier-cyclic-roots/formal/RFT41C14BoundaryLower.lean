module

public import RFT41C14BoundaryResidue

public section

/- Each target layer has its OWN node list. The common summation
   type can include repeated keys across the two source layers. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
open Polynomial
open scoped Classical

variable {n m k : ℕ} {q : ℂ}

variable {ι : Type} [Fintype ι]

/-- Linear combination of evaluated Newton divided differences for the paired test. -/
def ladder (ζ : ℂ) (a : ι → ℕ) (b : Fin k → ℕ) (v : ι → ℂ) (i j : ℕ) : ℂ :=
  ∑ s, aeval ζ (H (nodes b) (a s) i (nodes b j)) * v s

theorem advance_rows (ζ : ℂ) (a : ι → ℕ) (b : Fin k → ℕ) (v : ι → ℂ) (i j : ℕ) :
    (aeval ζ (nodes b j) - aeval ζ (nodes b i)) * ladder ζ a b v (i+1) j =
      ladder ζ a b v i j - ladder ζ a b v i i := by
  unfold ladder
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_assoc,← map_sub,← map_mul,divide,map_sub,sub_mul]

theorem descend_rows (ζ : ℂ) (a : ι → ℕ) (b : Fin k → ℕ) (v : ι → ℂ)
    (hn : Function.Injective (fun i => ζ^(b i)))
    (hv : ∀ j, (∑ s, ζ^(a s * b j) * v s) = 0)
    (i : ℕ) (j : Fin k) (h : i ≤ j.val) : ladder ζ a b v i j.val = 0 := by
  induction i generalizing j with
  | zero =>
    unfold ladder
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
    have t := advance_rows ζ a b v i j.val
    have li : ladder ζ a b v i i = 0 := ih l le_rfl
    rw [ih j (by omega),li,sub_self] at t
    exact (mul_eq_zero.mp t).resolve_left diff

theorem lowered (hq : IsPrimitiveRoot q 14) (a : ι → ℕ) (C : Cut k) (v : ι → ℂ)
    (test : ∀ i, (∑ j, (-q)^(a j * C.pow i) * v j) = 0)
    (i : Fin k) : (∑ j, aeval (-q) (term C i (a j)) * v j) = 0 :=
  descend_rows (-q) a C.pow v (C.nodes_ne hq) test i.val i le_rfl

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
