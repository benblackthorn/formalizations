module

public import RFSVKoszulHomotopy
public import RFSVKoszulDescent
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.ExteriorPower.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- A ladder in the ambient ring. The equations need not be a Gröbner basis. -/
structure Ladder (J : Ideal R) (t : R) (d : ℕ) where
  /-- Sequence of ideals in the regularity argument. -/
  I : ℕ → Ideal R
  /-- Sequence of elements adjoined along the chain of ideals. -/
  h : ℕ → R
  start : I 0 = Ideal.span {t}
  step : ∀ k, k < d → I (k + 1) = Ideal.span {h k} ⊔ I k
  represent : ∀ k, k < d → h k ∈ J ⊔ I k
  regular : ∀ k, k < d → ∀ x, h k * x ∈ I k → x ∈ I k

theorem wedge_top_zero {n : ℕ} (hn : Fintype.card ι < n) (v : Fin n → ι → R) :
    ExteriorAlgebra.ιMulti R n v = 0 := by
  let := exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := R)
    (Pi.basisFun R ι) (Pi.basisFun R ι).span_eq n (by rwa [Nat.card_eq_fintype_card])
  exact congrArg Subtype.val (Subsingleton.elim (exteriorPower.ιMulti R n v) 0)

omit [Fintype ι] in
theorem wedge_cons {n : ℕ} (a : ι → R) (v : Fin n → ι → R) :
    ExteriorAlgebra.ιMulti R (n + 1) (Matrix.vecCons a v) =
      ExteriorAlgebra.ι R a * ExteriorAlgebra.ιMulti R n v := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.tail_cons]

/-- Backward induction on the unused rungs. At stage k one only needs
cycles which are single exterior words of degree k + 1. -/
theorem word_exact {α : Type*} [Fintype α]
    (b : Module.Basis α R (ExteriorAlgebra R (ι → R)))
    (f : (ι → R) →ₗ[R] R) {t : R} (P : Ladder (LinearMap.range f) t (Fintype.card ι))
    (m k : ℕ) (hk : k + m = Fintype.card ι) (v : Fin (k + 1) → ι → R)
    (hz : Invisible (P.I k) (delta f (ExteriorAlgebra.ιMulti R _ v))) :
    ∃ y, Invisible (P.I k) (ExteriorAlgebra.ιMulti R _ v - delta f y) := by
  induction m generalizing k with
  | zero =>
      have htop : Fintype.card ι < k + 1 := by
        rw [← hk]
        exact Nat.lt_succ_self k
      refine ⟨0, ?_⟩
      rw [wedge_top_zero htop, map_zero, sub_zero]
      constructor
      intro ℓ
      rw [map_zero]
      exact (P.I k).zero_mem
  | succ m ih =>
      have hlt : k < Fintype.card ι := by
        rw [← hk]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos m)
      have hk' : k + 1 + m = Fintype.card ι := by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact hk
      obtain ⟨a, hw, hc⟩ := prefix_cycle f (P.represent k hlt) hz
      have hz' : Invisible (P.I (k + 1))
          (delta f (ExteriorAlgebra.ιMulti R _ (Matrix.vecCons a v))) := by
        rw [P.step k hlt, wedge_cons]
        exact hc
      have hb := ih (k + 1) hk' (Matrix.vecCons a v) hz'
      rw [P.step k hlt, wedge_cons] at hb
      exact descend_boundary b (delta f) (delta_sq f) (P.regular k hlt) hw hb

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
