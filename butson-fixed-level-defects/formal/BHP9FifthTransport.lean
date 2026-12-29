module

public import BHP9CubicJoint
public import BHT1LetterRanks

import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

public section

/- Only the spectral test at station 1 is needed. All coordinates remain ordered. -/
namespace BHP9.Packing.Fifth

open scoped ComplexConjugate
open Butson.SheetMeasure
open Butson.TensorScale.Literal
open Butson.TensorScale.Literal.Bridge (letters)

variable {K : Type} [Field K] {f g : K →+* ℂ}

/- Two embeddings of the same element of K. Quantifying over postcomposition
   lets us use conjugation without extending a Galois map to the whole of ℂ. -/
/-- After any common endomorphism the two values come from the same source element. -/
@[expose] def Link (f g : K →+* ℂ) (x y : ℂ) : Prop :=
  ∀ ρ : ℂ →+* ℂ, ∃ a : K, f a = ρ x ∧ g a = ρ y

namespace Link

variable {x y z w : ℂ}

theorem unique (h : Link f g x y) (k : Link f g z w) (e : x = z) : y = w := by
  obtain ⟨a, ha, ha'⟩ := h (RingHom.id ℂ)
  obtain ⟨b, hb, hb'⟩ := k (RingHom.id ℂ)
  have hab : a = b := f.injective (ha.trans (e.trans hb.symm))
  exact ha'.symm.trans ((congrArg g hab).trans hb')

theorem integral (h : Link f g x y) (hi : IsIntegral ℤ y) : IsIntegral ℤ x := by
  obtain ⟨a, ha, hb⟩ := h (RingHom.id ℂ)
  change f a = x at ha
  change g a = y at hb
  rw [← ha]
  rw [← hb] at hi
  exact (isIntegral_algHom_iff f.toIntAlgHom f.injective (x := a)).mpr
    ((isIntegral_algHom_iff g.toIntAlgHom g.injective (x := a)).mp hi)

theorem bar (h : Link f g x y) : Link f g (conj x) (conj y) :=
  fun ρ => h (ρ.comp (starRingEnd ℂ))

theorem real {r : ℝ} (h : Link f g (r : ℂ) y) : (y.re : ℂ) = y :=
  Complex.conj_eq_iff_re.mp (h.bar.unique h (Complex.conj_ofReal r))

theorem ofNat (m : ℕ) : Link f g (m : ℂ) (m : ℂ) :=
  fun ρ => ⟨(m : K), by simp, by simp⟩

theorem inv (h : Link f g x y) : Link f g x⁻¹ y⁻¹ := by
  intro ρ
  obtain ⟨a, h₁, h₂⟩ := h ρ
  exact ⟨a⁻¹, by rw [map_inv₀, h₁, map_inv₀], by rw [map_inv₀, h₂, map_inv₀]⟩

theorem mul (h : Link f g x y) (k : Link f g z w) : Link f g (x*z) (y*w) := by
  intro ρ
  obtain ⟨a, h₁, h₂⟩ := h ρ
  obtain ⟨b, k₁, k₂⟩ := k ρ
  exact ⟨a*b, by rw [map_mul, h₁, k₁, map_mul], by rw [map_mul, h₂, k₂, map_mul]⟩

theorem sub (h : Link f g x y) (k : Link f g z w) : Link f g (x-z) (y-w) := by
  intro ρ
  obtain ⟨a, h₁, h₂⟩ := h ρ
  obtain ⟨b, k₁, k₂⟩ := k ρ
  exact ⟨a-b, by rw [map_sub, h₁, k₁, map_sub], by rw [map_sub, h₂, k₂, map_sub]⟩

theorem add (h : Link f g x y) (k : Link f g z w) : Link f g (x+z) (y+w) := by
  intro ρ
  obtain ⟨a, h₁, h₂⟩ := h ρ
  obtain ⟨b, k₁, k₂⟩ := k ρ
  exact ⟨a+b, by rw [map_add, h₁, k₁, map_add], by rw [map_add, h₂, k₂, map_add]⟩

theorem sum {J : Type} [Fintype J] {v u : J → ℂ}
    (h : ∀ i, Link f g (v i) (u i)) : Link f g (∑ i, v i) (∑ i, u i) := by
  intro ρ
  let a (i : J) := Classical.choose (h i ρ)
  have e (i : J) : f (a i) = ρ (v i) ∧ g (a i) = ρ (u i) := Classical.choose_spec (h i ρ)
  refine ⟨∑ i, a i, ?_, ?_⟩
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (e i).1)
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (e i).2)

end Link

theorem embeddings {ζ : ℂ} (hz : IsPrimitiveRoot ζ 12) :
    ∃ f g : (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) →+* ℂ,
      ∀ x : ℂ, x^12 = 1 → Link f g x (x^5) := by
  let E := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let : IsCyclotomicExtension {12} ℚ E :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let irr := Polynomial.cyclotomic.irreducible_rat (n := 12) (by decide)
  let e := IsCyclotomicExtension.autEquivPow E irr
  let σ := e.symm (station true)
  let f : E →+* ℂ := E.val.toRingHom
  let g : E →+* ℂ := f.comp σ.toAlgHom.toRingHom
  refine ⟨f, g, ?_⟩
  intro x hx ρ
  have hρ : (ρ x)^12 = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨n, _, hn⟩ := hz.eq_pow_of_pow_eq_one hρ
  have hζ : ζ ∈ E := IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ) (by simp)
  let a : E := (⟨ζ, hζ⟩ : E)^n
  have ha : f a = ρ x := by
    change f ((⟨ζ, hζ⟩ : E)^n) = _
    rw [map_pow]
    exact hn
  have ha12 : a^12 = 1 := f.injective (by rw [map_pow, ha, hρ, map_one])
  have hσ : σ a = a ^ (↑(e σ) : ZMod 12).val :=
    IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E irr σ ha12
  have he : e σ = station true := e.apply_symm_apply _
  have hs : (↑(station true) : ZMod 12).val = 5 := by decide
  rw [he, hs] at hσ
  refine ⟨a, ha, ?_⟩
  change f (σ a) = _
  rw [hσ, map_pow, ha, map_pow]

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Entrywise pairing of two matrices through the two maps from a common ring. -/
def Aligned (f g : K →+* ℂ) (X Y : Matrix J J ℂ) : Prop :=
  ∀ i j, Link f g (X i j) (Y i j)

namespace Aligned

variable {X Y Z W : Matrix J J ℂ}

omit [Fintype J] in
theorem one : Aligned f g (1 : Matrix J J ℂ) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  by_cases hij : i = j
  · simpa [hij] using (Link.ofNat (f := f) (g := g) 1)
  · simpa [hij] using (Link.ofNat (f := f) (g := g) 0)

omit [Fintype J] [DecidableEq J] in
theorem vanish (h : Aligned f g X Y) (hx : X = 0) : Y = 0 := by
  have l : Link f g 0 0 := by simpa using (Link.ofNat (f := f) (g := g) 0)
  apply Matrix.ext
  intro i j
  exact (h i j).unique l (by rw [hx, Matrix.zero_apply])

omit [DecidableEq J] in
theorem mul (h : Aligned f g X Y) (k : Aligned f g Z W) :
    Aligned f g (X*Z) (Y*W) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Link.sum fun n => (h i n).mul (k n j)

omit [Fintype J] [DecidableEq J] in
theorem add (h : Aligned f g X Y) (k : Aligned f g Z W) :
    Aligned f g (X+Z) (Y+W) :=
  fun i j => (h i j).add (k i j)

omit [Fintype J] [DecidableEq J] in
theorem sub (h : Aligned f g X Y) (k : Aligned f g Z W) :
    Aligned f g (X-Z) (Y-W) :=
  fun i j => (h i j).sub (k i j)

omit [Fintype J] [DecidableEq J] in
theorem scale (h : Aligned f g X Y) {x y : ℂ} (k : Link f g x y) :
    Aligned f g (x • X) (y • Y) :=
  fun i j => k.mul (h i j)

theorem pow (h : Aligned f g X Y) (r : ℕ) : Aligned f g (X^r) (Y^r) := by
  induction r with
  | zero => simpa only [pow_zero] using (one (f := f) (g := g) (J := J))
  | succ r ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem transport (h : Aligned f g X Y) {t : ℝ} (s : Spectral X t) :
    Spectral Y ((Y.trace - 30) / 3).re := by
  let u := (Y.trace - 30) / 3
  have tr : Link f g X.trace Y.trace := by
    change Link f g (∑ i, X i i) (∑ i, Y i i)
    exact Link.sum (fun i => h i i)
  have c₃ : Link f g 3 3 := by simpa using (Link.ofNat (f := f) (g := g) 3)
  have c₃₀ : Link f g 30 30 := by simpa using (Link.ofNat (f := f) (g := g) 30)
  have ht : (X.trace - 30) / 3 = (t : ℂ) := by
    rw [s.tr]
    field_simp; ring
  have ht' : Link f g (t : ℂ) u := by
    dsimp only [u]
    rw [← ht, div_eq_mul_inv, div_eq_mul_inv]
    exact (tr.sub c₃₀).mul c₃.inv
  have hu : (u.re : ℂ) = u := ht'.real
  have e : Aligned f g (1 : Matrix J J ℂ) 1 := one
  change Spectral Y u.re
  constructor
  · rw [hu]
    dsimp only [u]
    field_simp; ring
  · rw [hu]
    exact ((h.sub e).mul (((h.pow 2).sub (h.scale ht')).add e)).vanish s.annihilate
  · rw [hu]
    exact fun hi => s.nonintegral (ht'.integral hi)

end Aligned

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
  (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12) (ht : ∀ i j, H i j ^ 12 = 1)
  (hb : Physical.Balanced H)

theorem ordered_fourth (b : Bool) :
    fourth H hz ht hb b = (letters 12 H (station b))^4 :=
  (map_pow (action H hz ht hb) (liftLetter H hz ht hb (station b)) 4).trans
    (congrArg (fun X : Matrix (I × I) (I × I) ℂ => X^4)
      (show action H hz ht hb (liftLetter H hz ht hb (station b)) =
          letters 12 H (station b) from
        congrArg (fun g : Ambient I => g.val)
          (liftLetter_for_readback H hz ht hb (station b))))

theorem station_five {t : ℝ} (s : Spectral (fourth H hz ht hb false) t) :
    Spectral (fourth H hz ht hb true) (((fourth H hz ht hb true).trace - 30) / 3).re := by
  obtain ⟨f, g, e⟩ := embeddings hz
  have a : Aligned f g (letters 12 H (station false)) (letters 12 H (station true)) := by
    have h₁ : (↑(station false) : ZMod 12).val = 1 := by decide
    have h₅ : (↑(station true) : ZMod 12).val = 5 := by decide
    have d := (Link.ofNat (f := f) (g := g) (Fintype.card I)).inv
    have m (i j : I) := e (H i j) (ht i j)
    intro i j
    simp only [letters, Cyclo.twist, rectangle, Matrix.of_apply, h₁, h₅, pow_one]
    exact d.mul ((((m i.1 j.2).mul (m j.1 j.2).bar).mul (m j.1 i.2)).mul (m i.1 i.2).bar)
  rw [ordered_fourth H hz ht hb false] at s
  rw [ordered_fourth H hz ht hb true]
  exact (a.pow 4).transport s

theorem both {t : ℝ} (s : Spectral (fourth H hz ht hb false) t) :
    ∃ τ : Bool → ℝ, τ false = t ∧ ∀ b, Spectral (fourth H hz ht hb b) (τ b) := by
  refine ⟨fun b => if b then (((fourth H hz ht hb true).trace - 30) / 3).re else t, rfl, ?_⟩
  intro b
  cases b
  · exact s
  · exact station_five H hz ht hb s

end BHP9.Packing.Fifth
