module

public import BHP3RectCarrier
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Mul


public section

/- Positive rectangle exponent, negative Fourier-column exponent.
Intended scale d = 1/10. Keep it symbolic, so no inversion or choice
of a cyclotomic realization is hidden in this reduction. -/
namespace BHP3Rect

/-- An additive character of the five residues with values in a commutative ring. -/
structure Phase (K : Type*) [CommRing K] where
  /-- Character value assigned to a residue. -/
  val : F → K
  /-- The zero residue contributes the multiplicative identity. -/
  zero : val 0 = 1
  /-- Addition of exponents multiplies character values. -/
  add : ∀ x y, val (x+y) = val x * val y

/-- Standard bilinear pairing on the plane over the field of five elements. -/
@[expose] def pairing (ν x : Plane) : F := ν.1 * x.1 + ν.2 * x.2

private theorem pair_add (ν y x : Plane) :
    pairing ν (y+x) = pairing ν y + pairing ν x := by
  change ν.1*(y.1+x.1) + ν.2*(y.2+x.2) = _
  unfold pairing
  ring1

private theorem pair_neg (ν x : Plane) : pairing ν (-x) = -pairing ν x := by
  change ν.1*(-x.1) + ν.2*(-x.2) = _
  unfold pairing
  ring1

variable {K : Type*} [CommRing K]

/-- Extend four amplitudes to a single Fourier mode with negative phase. -/
@[expose] def expand (χ : Phase K) (ν : Plane) (v : Bits → K) (a : Site) : K :=
  χ.val (-pairing ν (coord a)) * v (bits a)

-- Active convention: the translate has coefficient f(a) at move x a.
/-- Translation by a plane vector acts by the inverse character of frequency `ν`. -/
@[expose] def Active (χ : Phase K) (ν : Plane) (f : Site → K) : Prop :=
  ∀ a x, f a = χ.val (pairing ν x) * f (move x a)

theorem origin (χ : Phase K) (ν : Plane) (v : Bits → K) (A : Bits) :
    expand χ ν v (site A 0) = v A := by
  have hz : pairing ν 0 = 0 := by
    change ν.1*0 + ν.2*0 = 0
    rw [mul_zero, mul_zero, zero_add]
  unfold expand
  rw [coord_site, bits_site, hz, neg_zero, χ.zero, one_mul]

theorem active_expand (χ : Phase K) (ν : Plane) (v : Bits → K) :
    Active χ ν (expand χ ν v) := by
  intro a x
  have hb : bits (move x a) = bits a := rfl
  unfold expand
  rw [hb, coord_move, pair_add, ← mul_assoc, ← χ.add]
  rw [show pairing ν x + -(pairing ν (coord a) + pairing ν x) =
      -pairing ν (coord a) by ring1]

theorem active_iff (χ : Phase K) (ν : Plane) (f : Site → K) :
    Active χ ν f ↔ ∃! v : Bits → K, expand χ ν v = f := by
  constructor
  · intro h
    refine ⟨fun A => f (site A 0), ?_, ?_⟩
    · funext a
      have hm := move_site (bits a) (coord a) (-(coord a))
      rw [site_coord, add_neg_cancel] at hm
      have ha := h a (-(coord a))
      rw [hm, pair_neg] at ha
      exact ha.symm
    · intro v hv
      funext A
      exact (origin χ ν v A).symm.trans (congrFun hv (site A 0))
  · rintro ⟨v, hv, _⟩
    rw [← hv]
    exact active_expand χ ν v

/-- Scaled rectangle-character matrix with frequency multiplier `u`. -/
@[expose] def literal (χ : Phase K) (d : K) (u : F) : Matrix Site Site K :=
  Matrix.of fun a b => d * χ.val (u * rect a b)

/-- Gauss sum of an additive character with quadratic phase and linear frequency term. -/
@[expose] def gaussian (χ : Phase K) (u : F) (ν : Plane) (A B : Bits) : K :=
  ∑ y : Plane, χ.val (u * quad A B y - pairing ν y)

/-- Four-by-four Fourier block formed by scaling the quadratic sums. -/
@[expose] def block (χ : Phase K) (d : K) (u : F) (ν : Plane) : Matrix Bits Bits K :=
  Matrix.of fun A B => d * gaussian χ u ν A B

private theorem centered_term (χ : Phase K) (d : K) (u : F) (ν : Plane)
    (v : Bits → K) (A B : Bits) (x y : Plane) :
    literal χ d u (site A x) (site B (y+x)) * expand χ ν v (site B (y+x)) =
      χ.val (-pairing ν x) * ((d * χ.val (u * quad A B y - pairing ν y)) * v B) := by
  simp only [literal, Matrix.of_apply, expand, coord_site, bits_site, center, pair_add]
  rw [show -(pairing ν y + pairing ν x) = -pairing ν y + -pairing ν x by ring1,
    sub_eq_add_neg, χ.add, χ.add]
  ring1

private theorem row_action (χ : Phase K) (d : K) (u : F) (ν : Plane)
    (v : Bits → K) (A : Bits) (x : Plane) :
    (∑ b : Site, literal χ d u (site A x) b * expand χ ν v b) =
      χ.val (-pairing ν x) * ∑ B : Bits, block χ d u ν A B * v B := by
  rw [← Equiv.sum_comp (offsets x)
      (fun b => literal χ d u (site A x) b * expand χ ν v b),
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  change (∑ y : Plane, literal χ d u (site A x) (site B (y+x)) *
      expand χ ν v (site B (y+x))) =
    χ.val (-pairing ν x) * ((d * ∑ y : Plane,
      χ.val (u * quad A B y - pairing ν y)) * v B)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact centered_term χ d u ν v A B x y

theorem intertwine (χ : Phase K) (d : K) (u : F) (ν : Plane) (v : Bits → K) :
    (literal χ d u).mulVec (expand χ ν v) =
      expand χ ν ((block χ d u ν).mulVec v) := by
  funext a
  have h := row_action χ d u ν v (bits a) (coord a)
  rw [site_coord] at h
  exact h

-- Consume an actual Gaussian evaluation in precisely these coordinates.
theorem of_gaussian (χ : Phase K) (d : K) (u : F) (ν : Plane)
    (G : Matrix Bits Bits K) (h : ∀ A B, d * gaussian χ u ν A B = G A B)
    (v : Bits → K) :
    (literal χ d u).mulVec (expand χ ν v) = expand χ ν (G.mulVec v) := by
  have hg : block χ d u ν = G := by
    apply Matrix.ext
    intro A B
    exact h A B
  rw [intertwine, hg]

end BHP3Rect
