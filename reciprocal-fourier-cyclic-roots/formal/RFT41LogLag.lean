module

public import RFT41LogFourier
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import RFT41CyclicRatioCoordinates

public section

/- Only the central signed weights enter the lag equivalence. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℂ}
variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Time label of the zero residue. -/
@[expose] def origin (n : ℕ) : Mark n := .inl 0

/-- Reciprocal of the length transported into the coefficient algebra. -/
@[expose] def freqScale (A : Type*) [CommRing A] [Algebra ℂ A] (n : ℕ) :=
  algebraMap ℂ A (n : ℂ)⁻¹

theorem freqScale_eq (A : Type*) [CommRing A] [Algebra ℂ A] (n : ℕ) [NeZero n] :
    (n : A) * freqScale A n = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [freqScale,← map_natCast (algebraMap ℂ A) n,← map_mul,mul_inv_cancel₀ hn,map_one]

theorem open_iff (q : ℂ) (u : Triples n A) :
    onOpen (central n q) (origin n) u ↔
      X u 0 = 1 ∧ (∀ i, X u i * timeInv u i = 1) ∧
      (∀ j, Labelled.forward q (X u) j * freqInv u j = 1) := by
  rw [onOpen,origin,time_form]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g,fun i => by simpa only [time_form,timeInv] using h (.inl i),
      fun j => by simpa only [freq_form,freqInv] using h (.inr j)⟩
  · rintro ⟨g,x,t⟩
    refine ⟨g,?_⟩
    rintro (i|j)
    · rw [time_form]; exact x i
    · rw [freq_form]; exact t j

/-- Dephased bilinear lag equations. -/
@[expose] def lags (x y : G n → A) := Labelled.dephase (Labelled.lag x y)

/-- The dropped derivative really follows from Euler. The formula is
    valid in every commutative complex algebra A, including nonreduced A. -/
theorem signed_iff (hq : IsPrimitiveRoot q n) (u : Triples n A) :
    solves (central n q) (origin n) u ↔
      onOpen (central n q) (origin n) u ∧
      ∀ k, lags (X u) (timeInv u) k = 0 := by
  constructor
  · rintro ⟨op,h⟩
    obtain ⟨x₀,hxy,ht⟩ := (open_iff q u).mp op
    have d (i : G n) : Labelled.deriv q (timeInv u) (freqInv u) i = 0 :=
      (central_coeff q u i).symm.trans (h i)
    refine ⟨op,?_⟩
    intro k
    rw [lags,Labelled.hM hq (X u) (timeInv u) (freqInv u) x₀ hxy ht k]
    simp [Labelled.dephase,d]
  · rintro ⟨op,h⟩
    obtain ⟨x₀,hxy,ht⟩ := (open_iff q u).mp op
    have d (i : G n) (ne : i ≠ 0) : coeff (central n q) u i = 0 := by
      have g := Labelled.hB hq (X u) (timeInv u) (freqInv u) hxy ht
        (freqScale A n) (freqScale_eq A n) i
      rw [Labelled.dephase,ite_eq_right ne] at g
      rw [central_coeff,g]
      exact Finset.sum_eq_zero (fun k _ => by rw [show
        Labelled.dephase (Labelled.lag (X u) (timeInv u)) k = 0 from h k,mul_zero])
    refine ⟨op,?_⟩
    intro i
    by_cases ne : i = 0
    · subst i
      have e := euler (central n q) (central_balanced n q) op
      rw [Finset.sum_eq_single (0 : G n)] at e
      · rwa [x₀,mul_one] at e
      · intro j _ hn
        rw [d j hn,zero_mul]
      · simp
    · exact d i ne

end
end CyclicLocalizationFragment.LogChart
