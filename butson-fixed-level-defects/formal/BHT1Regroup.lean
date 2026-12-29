module

public import BHT1LiteralTower
public import BHT1DiagonalRanks
public import BHC5Rectangle
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Complex.Basic

public section

/- Explicitly regroup rows against columns before applying the tensor
   action. No entry from the conjugate factor changes place twice. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure
open Moments (tensor)
open scoped ComplexConjugate

variable {I J : Type}

/-- Reorder two pairs by collecting the first and second coordinates separately. -/
def regroup (I : Type) : (I × I) × (I × I) ≃ (I × I) × (I × I) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Convert two words to one word over the product alphabet using `e`. -/
@[expose] def zip (e : I × I ≃ J) (r : ℕ) : (Fin r → I) × (Fin r → I) ≃ (Fin r → J) where
  toFun p t := e (p.1 t,p.2 t)
  invFun a := (fun t => (e.symm (a t)).1,fun t => (e.symm (a t)).2)
  left_inv p := by
    apply Prod.ext
    · funext t
      exact congrArg Prod.fst (e.symm_apply_apply (p.1 t,p.2 t))
    · funext t
      exact congrArg Prod.snd (e.symm_apply_apply (p.1 t,p.2 t))
  right_inv a := by
    funext t
    exact e.apply_symm_apply (a t)

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem pair_rectangle (H : Matrix I I ℂ) (a b : (I × I) × (I × I)) :
    rectangle (pair H) a b = rectangle H (regroup I a).1 (regroup I b).1 *
      conj (rectangle H (regroup I a).2 (regroup I b).2) := by
  rcases a with ⟨⟨i,i'⟩,⟨j,j'⟩⟩
  rcases b with ⟨⟨k,k'⟩,⟨l,l'⟩⟩
  change (Fintype.card (I × I) : ℂ)⁻¹ *
      ((H i l * conj (H i' l')) * conj (H k l * conj (H k' l')) *
        (H k j * conj (H k' j')) * conj (H i j * conj (H i' j'))) =
    ((Fintype.card I : ℂ)⁻¹ * (H i l * conj (H k l) * H k j * conj (H i j))) *
    conj ((Fintype.card I : ℂ)⁻¹ * (H i' l' * conj (H k' l') * H k' j' * conj (H i' j')))
  rw [Fintype.card_prod,Nat.cast_mul,← pow_two,← inv_pow,pow_two]
  simp only [map_mul,map_inv₀,Complex.conj_natCast,starRingEnd_self_apply]
  ac_rfl

theorem tensor_rectangle (H : Matrix I I ℂ) (r : ℕ)
    (a b : (Fin r → I) × (Fin r → I)) :
    rectangle (tensor r H) a b =
      ∏ t, rectangle H (a.1 t,a.2 t) (b.1 t,b.2 t) := by
  change (Fintype.card (Fin r → I) : ℂ)⁻¹ *
      ((∏ t, H (a.1 t) (b.2 t)) * conj (∏ t, H (b.1 t) (b.2 t)) *
       (∏ t, H (b.1 t) (a.2 t)) * conj (∏ t, H (a.1 t) (a.2 t))) =
    ∏ t, (Fintype.card I : ℂ)⁻¹ *
      (H (a.1 t) (b.2 t) * conj (H (b.1 t) (b.2 t)) *
       H (b.1 t) (a.2 t) * conj (H (a.1 t) (a.2 t)))
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← inv_pow]
  simp only [map_prod,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

variable {G : Type*} [Group G] {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem lift_pair {H : Matrix I I ℂ} {A : G →* Matrix (I × I) (I × I) ℂ}
    {b : (ZMod q)ˣ → G}
    (read : ∀ u, A (b u) = rectangle (Cyclo.twist H u))
    (u : (ZMod q)ˣ) (i j : (I × I) × (I × I)) :
    rectangle (Cyclo.twist (pair H) u) i j =
      pairAction A (b u) (regroup I i) (regroup I j) := by
  rw [twist_pair,pair_rectangle]
  change _ = A (b u) (regroup I i).1 (regroup I j).1 *
    conj (A (b u) (regroup I i).2 (regroup I j).2)
  rw [read]

end Butson.TensorScale.Literal
