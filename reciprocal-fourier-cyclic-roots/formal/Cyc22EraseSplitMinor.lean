module

public import Cyc22EraseSplitPascal
public import Cyc22ElevenReduction

public section

/- Singular at q^12 implies singular at 1 over F_11, for the
   already divided polynomial matrix. The reverse implication is
   neither used nor true for arbitrary integer matrices. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
open scoped BigOperators Classical
open Polynomial

variable {q : ℂ} {m n : ℕ}

theorem at_complex (hq : IsPrimitiveRoot q 22) (h : n ≤ m)
    (U S : Fin m → Key) (W T : Fin n → Key)
    (si : Function.Injective S) (ti : Function.Injective T) :
    ((block U S W T).map (aeval (q^12))).det ≠ 0 := by
  let B := block U S W T
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  intro bad
  have hc : Cyc22.Prime11.liftAt (q^12) B.det = 0 := by
    have eqn := (Cyc22.Prime11.liftAt (q^12)).toRingHom.map_det B
    exact eqn.trans bad
  have hp := Cyc22.Prime11.at_one hw B.det hc
  have eqn := Cyc22.Prime11.residue.toRingHom.map_det B
  exact signed_det h U S W T si ti (eqn.symm.trans hp)

/-- Fourier evaluation on a list of layer coordinates. -/
@[expose] def evalList (q : ℂ) (S : Fin m → Key) (x : Fin m → ℂ) (u : Key) :=
  ∑ i, ((q^12)^u.val)^(S i).val * x i

theorem mixed_minor (hq : IsPrimitiveRoot q 22) (h : n ≤ m)
    (U S : Fin m → Key) (W T : Fin n → Key)
    (ui : Function.Injective U) (si : Function.Injective S)
    (wi : Function.Injective W) (ti : Function.Injective T)
    (x : Fin m → ℂ) (y : Fin n → ℂ)
    (neg : ∀ i, evalList q S x (U i) - evalList q T y (U i) = 0)
    (pos : ∀ j, evalList q S x (W j) + evalList q T y (W j) = 0) :
    x = 0 ∧ y = 0 := by
  let a : Index m n → Key := Sum.elim S T
  let v : Index m n → ℂ := Sum.elim x y
  let w : Index m n → ℂ := Sum.elim x (-y)
  let M := (block U S W T).map (aeval (q^12))
  have inj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr
        (isUnit_iff_ne_zero.mpr (at_complex hq h U S W T si ti)))
  have kill (r : Index m n) : (∑ k, M r k * v k) = 0 := by
    cases r with
    | inl i =>
      have z := lower hq U ui a w (by
        intro j
        rw [Fintype.sum_sum_type]
        change (∑ k, ((q^12)^(U j).val)^(S k).val * x k) +
          (∑ k, ((q^12)^(U j).val)^(T k).val * (-y k)) = 0
        simpa only [evalList,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg] using neg j) i
      rw [Fintype.sum_sum_type] at z ⊢
      change (∑ k, aeval (q^12) (atom U i (S k)) * x k) +
        (∑ k, aeval (q^12) (atom U i (T k)) * (-y k)) = 0 at z
      change (∑ k, aeval (q^12) (atom U i (S k)) * x k) +
        (∑ k, aeval (q^12) (-atom U i (T k)) * y k) = 0
      simpa only [map_neg,neg_mul,mul_neg] using z
    | inr j =>
      have z := lower hq W wi a v (by
        intro i
        rw [Fintype.sum_sum_type]
        exact pos i) j
      rw [Fintype.sum_sum_type] at z ⊢
      exact z
  have zv : v = 0 := by
    apply inj
    funext r
    change (∑ k, M r k * v k) = ∑ k, M r k * (0 : ℂ)
    simp [kill]
  exact ⟨funext fun i => congrFun zv (.inl i),funext fun j => congrFun zv (.inr j)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
end
