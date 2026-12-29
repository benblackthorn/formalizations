module

public import BHP6DitaOperator

public section

noncomputable section

namespace BHP6.Dita
open Complex
open BHT11Prime.MarkCut
open scoped BigOperators ComplexConjugate

/-- Symmetric and skew velocity components with diagonal and origin constraints. -/
structure Polar (p x : Vel) : Prop where
  /-- The symmetric component has zero diagonal. -/
  diag : ∀ i, p i i = 0
  /-- Interchanging indices preserves the symmetric component. -/
  sym : ∀ i j, p j i = p i j
  /-- Interchanging indices negates the skew component. -/
  skew : ∀ i j, x j i = -x i j
  /-- The skew component vanishes on the origin column. -/
  base : ∀ i, x i Site.o = 0

/-- Multiply the real velocity entrywise by the off-diagonal phase matrix. -/
@[expose] def film (c : ℂ) (X : Vel) : Mat := Matrix.of fun i j => S c i j * (X i j : ℂ)

variable {p x : Vel}

theorem forward (c : ℂ) (h : Polar p x) (i j : Site) :
    W c i j * ((p+x) i j : ℂ) = I * ((film c p + film c x) i j) := by
  by_cases ne : i = j
  · subst j
    have zz : x i i = 0 := by linear_combination (1/2 : ℝ) * h.skew i i
    simp [film, diagonal, h.diag i, zz]
  · simp [W, J, film, ne]; ring

theorem backward (c : ℂ) (h : Polar p x) (i j : Site) :
    conj (W c j i) * ((p+x) j i : ℂ) = -I * ((film c p - film c x) i j) := by
  calc
    _ = conj (W c j i * ((p+x) j i : ℂ)) := by rw [map_mul, conj_ofReal]
    _ = _ := by
      rw [forward c h]
      simp only [Matrix.add_apply, Matrix.sub_apply, film, Matrix.of_apply, map_mul,
        map_add, map_neg, conj_ofReal, conj_I, herm, h.sym i j, h.skew i j, ofReal_neg]
      ring

theorem row_action (c : ℂ) (h : Polar p x) (i j : Site) :
    (∑ k, W c i k * conj (W c j k) *
      (ofRealHom ((p+x) i k) - ofRealHom ((p+x) j k))) =
        I * (leftSide c (film c p) (film c x)) i j := by
  unfold leftSide
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = W c i k * ((p+x) i k : ℂ) * conj (W c j k) -
        W c i k * (conj (W c j k) * ((p+x) j k : ℂ)) := by
          change W c i k * conj (W c j k) * (((p+x) i k : ℂ) - ((p+x) j k : ℂ)) = _
          ring
    _ = _ := by
      rw [forward c h i k, backward c h k j, reverse c j k]
      ring

theorem reduced {c : ℂ} (hc : c * conj c = 1) (h : Polar p x) :
    Ordered ofRealHom (W c) (p+x) ↔ rightSide c (film c p) (film c x) = 0 := by
  rw [← operator hc]
  constructor
  · intro good
    apply Matrix.ext
    intro i j
    have vanish : (∑ k, W c i k * conj (W c j k) *
        (ofRealHom ((p+x) i k) - ofRealHom ((p+x) j k))) = 0 := by
      by_cases e : i = j
      · simp [e]
      · exact good i j e
    rw [row_action c h] at vanish
    exact (mul_eq_zero.mp vanish).resolve_left I_ne_zero
  · intro e i j _
    rw [row_action c h, e, Matrix.zero_apply, mul_zero]

end BHP6.Dita
