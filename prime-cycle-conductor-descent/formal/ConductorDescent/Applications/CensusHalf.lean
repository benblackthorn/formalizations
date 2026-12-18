module

public import ConductorDescent.Applications.CensusMoves
import Mathlib.Analysis.Complex.Basic

/-!
# The conjugating half-turn

The involution survives translations, changes of units, adjunction
and exchange. Negating an exponent conjugates the corresponding entry.
-/

public section

namespace ConductorDescent.Census

variable {P : Words}

theorem Half.translate (h : Half P) (u v : ZMod 24) : Half (translate u v P) := by
  intro x
  simp only [Census.translate, shift, add_right_comm x (12 : ZMod 24), (h _).1, (h _).2, true_and]

theorem Half.dilate (h : Half P) {m : ZMod 24} (hm : m * m = 1) :
    Half (dilate m P) := by
  have he : m * 12 = 12 :=
    (by decide : ∀ u : ZMod 24, u * u = 1 → u * 12 = 12) m hm
  intro x
  simp only [Census.dilate, mul_add, he, (h _).1, (h _).2, true_and]

theorem Half.scale (h : Half P) (k : ZMod 5) : Half (scale k P) := by
  intro x
  simp only [Census.scale, (h _).1, (h _).2, mul_neg, true_and]

theorem Half.first_adjoint (h : Half P) : Half (adjoint P.1, P.2) := by
  intro x
  refine ⟨?_, (h x).2⟩
  simp only [adjoint, neg_add, show -(12 : ZMod 24) = 12 by decide, (h _).1]

theorem Half.swap (h : Half P) : Half P.swap := fun x => (h x).symm

theorem Half.second_adjoint (h : Half P) : Half (P.1, adjoint P.2) :=
  h.swap.first_adjoint.swap

theorem neg_letter {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (d : ZMod 5) :
    ζ ^ (-d).val = star (ζ ^ d.val) := by
  have he : (-d).val = (5 - d.val) % 5 := by revert d; decide
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide)
  rw [he, ← pow_eq_pow_mod _ hζ.pow_eq_one,
    pow_sub₀ _ (hζ.ne_zero (by decide)) d.val_lt.le, hζ.pow_eq_one, one_mul]
  symm
  exact eq_inv_of_mul_eq_one_right (by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hn,
      one_pow, one_pow, Complex.ofReal_one])

theorem Half.conjugates (h : Half P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (x : CyclicTime 24) :
    (evaluate ζ P).1 (x * Multiplicative.ofAdd 12) = star ((evaluate ζ P).1 x) ∧
    (evaluate ζ P).2 (x * Multiplicative.ofAdd 12) = star ((evaluate ζ P).2 x) := by
  change ζ ^ (P.1 (x.toAdd + 12)).val = star (ζ ^ (P.1 x.toAdd).val) ∧
    ζ ^ (P.2 (x.toAdd + 12)).val = star (ζ ^ (P.2 x.toAdd).val)
  rw [(h x.toAdd).1, (h x.toAdd).2, neg_letter hζ, neg_letter hζ]
  exact ⟨rfl, rfl⟩

end ConductorDescent.Census
