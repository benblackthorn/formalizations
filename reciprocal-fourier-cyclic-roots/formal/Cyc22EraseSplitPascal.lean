module

public import Cyc22EraseSplitNewton
public import RFT21PrimePascal

public section

/- The short exponent list is independent of the long list. An
   exponent appearing on both bits is legal. The coefficient 2 is
   cancelled only at the residue place of characteristic eleven. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
open scoped BigOperators Classical
open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {m n : ℕ}

/-- Binomial moment of a coefficient vector over the eleven-element field. -/
@[expose] def bin (S : Fin m → Key) (v : Fin m → F) (r : ℕ) :=
  ∑ i, ((S i).val.choose r : F) * v i

theorem cast_key (i : Key) : ((i.val : F) : Fin 11) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem bin_zero (S : Fin m → Key) (inj : Function.Injective S) (v : Fin m → F)
    (zero : ∀ j : Fin m, bin S v j.val = 0) : v = 0 := by
  let M : Matrix (Fin m) (Fin m) F := Matrix.of fun j i =>
    ((S i).val.choose j.val : F)
  have distinct : Function.Injective (fun i => ((S i).val : F)) := by
    intro i j eqn
    apply inj
    exact (cast_key (S i)).symm.trans (eqn.trans (cast_key (S j)))
  have d : M.det ≠ 0 :=
    pascal (fun i => (S i).val) distinct M (fun _ _ => rfl)
  have h : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr d))
  apply h
  funext j
  change bin S v j.val = ∑ i, M j i * (0 : F)
  simp [zero]

theorem signed_zero (h : n ≤ m) (S : Fin m → Key) (T : Fin n → Key)
    (si : Function.Injective S) (ti : Function.Injective T)
    (x : Fin m → F) (y : Fin n → F)
    (neg : ∀ i : Fin m, bin S x i.val - bin T y i.val = 0)
    (pos : ∀ j : Fin n, bin S x j.val + bin T y j.val = 0) :
    x = 0 ∧ y = 0 := by
  have z : y = 0 := by
    apply bin_zero T ti
    intro j
    let i : Fin m := ⟨j.val,lt_of_lt_of_le j.isLt h⟩
    have e : bin S x j.val - bin T y j.val = 0 := neg i
    have t : 2 * bin T y j.val = 0 := by
      calc
        _ = (bin S x j.val + bin T y j.val) - (bin S x j.val - bin T y j.val) := by ring
        _ = 0 := by rw [pos,e,sub_zero]
    exact (mul_eq_zero.mp t).resolve_left (by decide)
  refine ⟨bin_zero S si x ?_,z⟩
  intro i
  simpa [z,bin] using neg i

/-- Disjoint index set of the two blocks in the lowering matrix. -/
abbrev Index (m n : ℕ) := Fin m ⊕ Fin n

/-- Polynomial block matrix with the upper right kernel entries negated. -/
@[expose] def block (U S : Fin m → Key) (W T : Fin n → Key) :
    Matrix (Index m n) (Index m n) ℤ[X] := Matrix.of
  (Sum.elim
    (fun j => Sum.elim (fun i => atom U j (S i)) (fun i => -atom U j (T i)))
    (fun j => Sum.elim (fun i => atom W j (S i)) (fun i => atom W j (T i))))

theorem signed_det (h : n ≤ m) (U S : Fin m → Key) (W T : Fin n → Key)
    (si : Function.Injective S) (ti : Function.Injective T) :
    ((block U S W T).map (aeval (1 : F))).det ≠ 0 := by
  let M := (block U S W T).map (aeval (1 : F))
  have inj : Function.Injective M.mulVec := by
    intro v w eqn
    have kill (r : Index m n) : (∑ k, M r k * (v-w) k) = 0 := by
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun eqn r)
    let x (i : Fin m) := (v-w) (.inl i)
    let y (j : Fin n) := (v-w) (.inr j)
    have neg (i : Fin m) : bin S x i.val - bin T y i.val = 0 := by
      have t := kill (.inl i)
      rw [Fintype.sum_sum_type] at t
      change (∑ k, aeval (1 : F) (atom U i (S k)) * x k) +
             (∑ k, aeval (1 : F) (-atom U i (T k)) * y k) = 0 at t
      simpa only [reduce_atom,map_neg,neg_mul,Finset.sum_neg_distrib,
        bin,sub_eq_add_neg] using t
    have pos (j : Fin n) : bin S x j.val + bin T y j.val = 0 := by
      have t := kill (.inr j)
      rw [Fintype.sum_sum_type] at t
      change (∑ k, aeval (1 : F) (atom W j (S k)) * x k) +
             (∑ k, aeval (1 : F) (atom W j (T k)) * y k) = 0 at t
      simpa only [reduce_atom,bin] using t
    obtain ⟨sx,sy⟩ := signed_zero h S T si ti x y neg pos
    apply sub_eq_zero.mp
    funext k
    cases k with
    | inl i => exact congrFun sx i
    | inr j => exact congrFun sy j
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
end
