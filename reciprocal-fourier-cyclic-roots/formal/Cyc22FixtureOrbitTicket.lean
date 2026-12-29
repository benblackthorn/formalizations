module

public import Cyc22FixtureAffine
public import Cyc22FixtureFirst
public import Cyc22FixtureSecond
public import Cyc22PrimitiveEleven

public section

/- Shared interface only. Each original mask carries its own three
arrays. A dependence on one mask does not prove a second dependence. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport

/-- Eight row coefficients at each of ten prime-field points. -/
abbrev Coeff (p : ℕ) := D → Fin 8 → ZMod p
/-- Nine-by-nine matrix of signed eleventh-root exponents. -/
abbrev Code := Matrix (Fin 9) (Fin 9) Mark
/-- Eight-by-eight candidate pivot inverse over the first prime field. -/
abbrev Inverse := Matrix (Fin 8) (Fin 8) (ZMod 90971)

/-- Reconstruction equation for the omitted row in one column at a sample point. -/
abbrev rowEq {p : ℕ} (C : Code) (x : D → ZMod p) (d : Coeff p)
    (k : D) (j : Fin 9) : Prop :=
  (∑ i, d k i * sample C (x k) (ρ i) j) = sample C (x k) 4 j

/-- Entry test for the left inverse of the transported pivot. -/
abbrev leftEq (C : Code) (W : Inverse) (i j : Fin 8) : Prop :=
  (W * (sample C (First.x 0)).submatrix ρ κ) i j = (1 : Inverse) i j

theorem from_arrays
    {K : Type} [Field K] [CharZero K] {q : K} (hq : IsPrimitiveRoot q 22)
    (X Y : Nine) (d : Coeff 90971) (g : Coeff 91081) (W : Inverse)
    (hd : ∀ k j, rowEq (packed X Y) First.x d k j)
    (hg : ∀ k j, rowEq (packed X Y) Second.x g k j)
    (hw : ∀ i j, leftEq (packed X Y) W i j) :
    (table q X Y).rank = 8 := by
  let C := packed X Y
  have live : Live ((sample C (First.x 0)).submatrix ρ κ) := by
    refine ⟨W, ?_⟩
    intro i j
    unfold productCell
    exact decide_eq_true (hw i j)
  have u : ∀ k, Upper 8 (sample C (First.x k)) :=
    fun k => extend_row _ (d k) (hd k)
  have v : ∀ k, Upper 8 (sample C (Second.x k)) :=
    fun k => extend_row _ (g k) (hg k)
  have hn := negative11 hq
  obtain ⟨hz, hi⟩ := primitive_data hn
  rw [← sample_table X Y q hn.pow_eq_one]
  exact sample_rank hz hi First.good Second.good C (by decide) ρ κ
    (Or.inl ⟨0, live⟩) (fun _ => u) (fun _ => v)

end Cyc22.Eleven.Fixture.Transport
end
