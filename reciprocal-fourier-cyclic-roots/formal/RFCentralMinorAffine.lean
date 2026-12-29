module

public import RFCentralMinorDilation

public section

namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

noncomputable section

/-- A row/column translation multiplies a Fourier minor by a
single phase of modulus one, the same for every determinant term. -/
theorem minor_translate {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (c d k : ZMod 11) (a b : Fin 4 → ZMod 11) :
    Matrix.det (fun i j : Fin 4 => character q k ((a i+c)*(b j+d))) =
      character q k ((∑ i, a i)*d+c*(∑ j, b j)+4*c*d) *
      Matrix.det (fun i j : Fin 4 => character q k (a i*b j)) := by
  change (Matrix.of (fun i j : Fin 4 => character q k ((a i+c)*(b j+d)))).det =
    character q k ((∑ i, a i)*d+c*(∑ j, b j)+4*c*d) *
      (Matrix.of (fun i j : Fin 4 => character q k (a i*b j))).det
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ i : Fin 4, character q k ((a (σ i)+c)*(b i+d))) =
    character q k ((∑ i, a i)*d+c*(∑ j, b j)+4*c*d) *
      (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin 4, character q k (a (σ i)*b i))
  rw [character_sum hq, character_sum hq]
  have hsum : (∑ i : Fin 4, a (σ i)) = ∑ i, a i :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have he : (∑ i : Fin 4, (a (σ i)+c)*(b i+d)) =
      (∑ i, a (σ i)*b i)+((∑ i, a i)*d+c*(∑ i, b i)+4*c*d) := by
    calc
      _ = ∑ i : Fin 4, (a (σ i)*b i+a (σ i)*d+(c*b i)+c*d) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hsum]
        ring
  rw [he, character_add hq]
  ring

end
end RF.Central11.CoefficientSaturation
