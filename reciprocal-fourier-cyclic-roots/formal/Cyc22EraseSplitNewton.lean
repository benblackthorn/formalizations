module

public import Cyc22EraseSplitProjection
public import RFT21PrimeNewton

public section

/- Separate Newton reduction within ONE actual missing-bit list.
   The division identity holds integrally. Cancellation at a pair of
   nodes is used only over C, and only inside the indicated list. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
open scoped BigOperators Classical
open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime

variable {q : ℂ} {m : ℕ}

export Legendre.Kary.Signed.C22PrimeNewton (F)

/-- Monomial at the indexed node, with value one beyond the list. -/
@[expose] def nodes (B : Fin m → Key) (r : ℕ) : ℤ[X] :=
  if h : r < m then X^(B ⟨r,h⟩).val else 1

/-- Polynomial kernel entry at one of the monomial nodes. -/
@[expose] def atom (B : Fin m → Key) (j : Fin m) (i : Key) :=
  H (nodes B) i.val j.val (nodes B j.val)

theorem reduce_atom (B : Fin m → Key) (j : Fin m) (i : Key) :
    aeval (1 : F) (atom B j i) = (i.val.choose j.val : F) := by
  have unit (r : ℕ) : aeval (1 : F) (nodes B r) = 1 := by
    by_cases lt : r < m
    · simp [nodes,lt]
    · simp [nodes,lt]
  exact at_one (nodes B) unit _ _

theorem read_node (q : ℂ) (B : Fin m → Key) (j : Fin m) :
    aeval (q^12) (nodes B j.val) = (q^12)^(B j).val := by
  simp [nodes,j.isLt]

theorem separate_nodes (hq : IsPrimitiveRoot q 22)
    (B : Fin m → Key) (inj : Function.Injective B)
    (i j : Fin m) (lt : i.val < j.val) :
    aeval (q^12) (nodes B j.val) - aeval (q^12) (nodes B i.val) ≠ 0 := by
  rw [read_node,read_node]
  apply sub_ne_zero.mpr
  intro eqn
  have node_id (t : Key) : q^(tag false t).val = (q^12)^t.val := by
    rw [tag_power hq]
    change q^(11 * 0 + 12 * t.val) = (q^12)^t.val
    simp only [mul_zero,zero_add,pow_mul]
  have h := power_label hq (tag false (B j)) (tag false (B i))
    ((node_id _).trans (eqn.trans (node_id _).symm))
  have hp := congrArg peel h
  rw [peel_tag,peel_tag] at hp
  have e : j = i := inj (congrArg Prod.snd hp)
  exact (Nat.ne_of_lt lt) (congrArg Fin.val e.symm)

variable {ι : Type} [Fintype ι]

/-- Weighted evaluation of the node kernel at the twelfth power of the root. -/
@[expose] def moment (q : ℂ) (B : Fin m → Key) (a : ι → Key) (v : ι → ℂ)
    (r : ℕ) (j : Fin m) : ℂ :=
  ∑ k, aeval (q^12) (H (nodes B) (a k).val r (nodes B j.val)) * v k

theorem zeroth (q : ℂ) (B : Fin m → Key) (a : ι → Key)
    (v : ι → ℂ) (j : Fin m) :
    moment q B a v 0 j = ∑ k, ((q^12)^(B j).val)^(a k).val * v k := by
  simp only [moment,first,map_pow,read_node]

theorem next_row (q : ℂ) (B : Fin m → Key) (a : ι → Key) (v : ι → ℂ)
    (i j : Fin m) :
    (aeval (q^12) (nodes B j.val) - aeval (q^12) (nodes B i.val)) *
      moment q B a v (i.val + 1) j =
      moment q B a v i.val j - moment q B a v i.val i := by
  unfold moment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  have e := congrArg (fun p : ℤ[X] => aeval (q^12) p)
    (divide (nodes B) (a k).val i.val (nodes B j.val))
  simp only [map_mul,map_sub] at e
  rw [← mul_assoc,e,sub_mul]

theorem lower (hq : IsPrimitiveRoot q 22)
    (B : Fin m → Key) (inj : Function.Injective B)
    (a : ι → Key) (v : ι → ℂ)
    (zero : ∀ j : Fin m, (∑ k, ((q^12)^(B j).val)^(a k).val * v k) = 0)
    (j : Fin m) : (∑ k, aeval (q^12) (atom B j (a k)) * v k) = 0 := by
  suffices rows : ∀ r : ℕ, ∀ t : Fin m, r ≤ t.val → moment q B a v r t = 0 from
    rows j.val j le_rfl
  intro r
  induction r with
  | zero =>
    intro t _
    rw [zeroth,zero]
  | succ r ih =>
    intro t ht
    let i : Fin m := ⟨r,lt_of_lt_of_le (Nat.lt_succ_self _) (ht.trans t.isLt.le)⟩
    have lt : i.val < t.val := ht
    have eqn := next_row q B a v i t
    rw [ih t lt.le,ih i le_rfl,sub_zero] at eqn
    exact (mul_eq_zero.mp eqn).resolve_left (separate_nodes hq B inj i t lt)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
end
