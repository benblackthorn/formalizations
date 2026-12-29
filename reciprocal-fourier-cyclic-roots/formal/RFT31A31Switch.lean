module

public import RFT31A31Compare

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- Precisely the invariance under a common polynomial substitution
that fixes y. No hypothesis of arbitrary complex conjugation invariance. -/
@[expose] def Still31 (y X : ℂ) : Prop :=
  ∀ z w : ℂ, Path31 z w y y → Path31 z w X X

theorem blank31 {u y M X Z : ℂ} {A : ℤ} (hu : u^3 = 1)
    (hy : y^13 = 1) (hA : A ≠ 0)
    (fm : Still31 y M) (fx : Still31 y X) (fz : Still31 y Z)
    (h : (A : ℂ)+(u^2-u)*(M+(X-Z))=0) : False := by
  have g : (A : ℂ)+(u-u^2)*(M+(X-Z))=0 := by
    refine flip31 hu hy ?_ h
    intro z w f b k
    have word := (fm z w k).add ((fx z w k).sub (fz z w k))
    exact (Path31.int (z:=z) (w:=w) A).add ((b.sub f).mul word)
  have e : (A : ℂ) = 0 := by linear_combination (h+g)/2
  exact hA (by exact_mod_cast e)

theorem paint31 {u y M X Z : ℂ} {A : ℤ} (j : Bool)
    (hu : IsPrimitiveRoot u 3) (hy : y^13 = 1)
    (fm : Still31 y M) (fx : Still31 y X) (fz : Still31 y Z)
    (h : (A : ℂ)+(u^2-u)*(M+(wing31 u j*X-wing31 u (!j)*Z))=0) :
    X = M - (sign j*(A : ℚ)/3) • (1 : ℂ) := by
  have g : (A : ℂ)+(u-u^2)*(M+(wing31 u (!j)*X-wing31 u j*Z))=0 := by
    refine flip31 hu.pow_eq_one hy ?_ h
    intro z w f b k
    have a : Path31 z w (wing31 u j) (wing31 u (!j)) := by
      cases j
      · exact f
      · exact b
    have a' : Path31 z w (wing31 u (!j)) (wing31 u j) := by
      cases j
      · exact b
      · exact f
    have word := (fm z w k).add ((a.mul (fx z w k)).sub (a'.mul (fz z w k)))
    exact (Path31.int (z:=z) (w:=w) A).add ((b.sub f).mul word)
  have g' : (A : ℂ)-(u^2-u)*(M+(wing31 u (!j)*X-wing31 u j*Z))=0 := by
    linear_combination g
  have t := compare_pair31 (opposite31 hu j).uv_sum (wing_sign31 u j)
    (sign_sq31 j) (cubic_pair31 hu).square h g'
  linear_combination (t + spike_scale31 j A)/3

end RFT31.OriginalSix.Pilot
