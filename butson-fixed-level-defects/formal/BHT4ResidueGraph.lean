module

public import BHT4TraceDenominator
public import Mathlib.Data.Int.Cast.Lemmas

/- The graph below reduces INTEGER four-term words.
   No ring map from a characteristic-zero field to a finite field is used. -/
namespace BHP3CRT.Cubic

/-- Evaluate four integral coefficients in ascending powers of the generator. -/
@[expose] public def digits4 {R : Type*} [CommRing R] (z : R) (a b c d : ℤ) : R :=
  (a : R) + (b : R)*z + (c : R)*z^2 + (d : R)*z^3

variable {K : Type*} [Field K] {z x y : K} {u v : ZMod 11}

/-- Simultaneous evaluation of one integral cubic at `z` and at three modulo eleven. -/
@[expose] public def Reads11 (z x : K) (u : ZMod 11) : Prop :=
  ∃ a b c d : ℤ, x = digits4 z a b c d ∧ u = digits4 3 a b c d

namespace Reads11

public theorem integer (z : K) (n : ℤ) : Reads11 z (n : K) (n : ZMod 11) :=
  ⟨n, 0, 0, 0, by simp [digits4], by simp [digits4]⟩

public theorem generator (z : K) : Reads11 z z 3 :=
  ⟨0, 1, 0, 0, by simp [digits4], by simp [digits4]⟩

public theorem add (rx : Reads11 z x u) (ry : Reads11 z y v) : Reads11 z (x+y) (u+v) := by
  obtain ⟨a,b,c,d,rfl,rfl⟩ := rx
  obtain ⟨e,f,g,h,rfl,rfl⟩ := ry
  refine ⟨a+e,b+f,c+g,d+h,?_,?_⟩ <;> unfold digits4 <;>
    simp only [Int.cast_add] <;> ring

private theorem scale (rx : Reads11 z x u) (n : ℤ) :
    Reads11 z ((n : K)*x) ((n : ZMod 11)*u) := by
  obtain ⟨a,b,c,d,rfl,rfl⟩ := rx
  refine ⟨n*a,n*b,n*c,n*d,?_,?_⟩ <;> unfold digits4 <;>
    simp only [Int.cast_mul] <;> ring

public theorem sub (rx : Reads11 z x u) (ry : Reads11 z y v) : Reads11 z (x-y) (u-v) := by
  have ny : Reads11 z (-y) (-v) := by simpa using scale ry (-1)
  simpa only [sub_eq_add_neg] using add rx ny

private theorem shift {R : Type*} [CommRing R] {t : R} (ht : phi t = 0) (a b c d : ℤ) :
    digits4 t a b c d * t = digits4 t (-d) (a-d) (b-d) (c-d) := by
  calc
    _ = digits4 t (-d) (a-d) (b-d) (c-d) + (d : R)*phi t := by
      unfold digits4 phi
      simp only [Int.cast_sub, Int.cast_neg]
      ring
    _ = _ := by rw [ht, mul_zero, add_zero]

private theorem step (h : phi z = 0) (rx : Reads11 z x u) : Reads11 z (x*z) (u*3) := by
  obtain ⟨a,b,c,d,rfl,rfl⟩ := rx
  exact ⟨-d,a-d,b-d,c-d,shift h a b c d,shift residue_phi a b c d⟩

private theorem times {R : Type*} [CommRing R] (t w : R) (a b c d : ℤ) :
    digits4 t a b c d * w =
      (a : R)*w + (b : R)*(w*t) + (c : R)*(w*t*t) + (d : R)*(w*t*t*t) := by
  unfold digits4
  ring

public theorem mul (h : phi z = 0) (rx : Reads11 z x u) (ry : Reads11 z y v) :
    Reads11 z (x*y) (u*v) := by
  obtain ⟨a,b,c,d,rfl,rfl⟩ := rx
  have q1 := step h ry
  have q2 := step h q1
  have q3 := step h q2
  rw [times z y, times 3 v]
  exact add (add (add (scale ry a) (scale q1 b)) (scale q2 c)) (scale q3 d)

public theorem zero [CharZero K] (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (t : Reads11 z 0 u) : u = 0 := by
  obtain ⟨a,b,c,d,e,f⟩ := t
  have hi (n : ℤ) : σ (Int.castRingHom K n) = Int.castRingHom K n := map_intCast σ n
  have G := trace_digits (Int.castRingHom K) σ h hz hi (x := 0)
    (a := a) (b := b) (c := c) (d := d) e
  simp only [zero_mul, sub_self] at G
  have kill {r : ℤ} (he : 0 = Int.castRingHom K (5*r)) : r = 0 := by
    have inj : Function.Injective (fun n : ℤ => (n : K)) := Int.cast_injective
    have ee : ((5*r : ℤ) : K) = ((0 : ℤ) : K) := by rw [Int.cast_zero]; exact he.symm
    exact (mul_eq_zero.mp (inj ee)).resolve_left (by decide)
  rw [f, kill G.1, kill G.2.1, kill G.2.2.1, kill G.2.2.2]
  simp [digits4]

public theorem unique [CharZero K] (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (rx : Reads11 z x u) (ry : Reads11 z x v) : u = v := by
  have e := sub rx ry
  rw [sub_self] at e
  exact sub_eq_zero.mp (zero σ h hz e)

end Reads11

/-- Cubic for ten times a generic root, with all denominators cleared. -/
@[expose] public def cleared {R : Type*} [CommRing R] (t w : R) :=
  w*w*w - 5*(t+t*t)*(w*w) - 50*(t+t*t)*w + 1000*(t*t*t)

public theorem clear_at_five {R : Type*} [CommRing R] (t w : R) :
    cleared t (5*w) = 5^3 * scaled t w := by unfold cleared scaled; ring

private theorem read_cleared (h : phi z = 0) (rx : Reads11 z x u) :
    Reads11 z (cleared z x) (cleared 3 u) := by
  have a := Reads11.generator z
  have b := a.add (Reads11.mul h a a)
  have c5 : Reads11 z 5 5 := by simpa using Reads11.integer z 5
  have c50 : Reads11 z 50 50 := by simpa using Reads11.integer z 50
  have c1000 : Reads11 z 1000 1000 := by simpa using Reads11.integer z 1000
  have sq := Reads11.mul h rx rx
  have m := Reads11.mul h (Reads11.mul h c5 b) sq
  have n := Reads11.mul h (Reads11.mul h c50 b) rx
  have k := Reads11.mul h c1000 (Reads11.mul h (Reads11.mul h a a) a)
  exact (((Reads11.mul h sq rx).sub m).sub n).add k

variable [CharZero K]

public theorem scaled_no_root_of_word (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (rx : Reads11 z (5*x) u) : scaled z x ≠ 0 := by
  intro hx
  have T := read_cleared h rx
  rw [clear_at_five, hx, mul_zero] at T
  have e := Reads11.zero σ h hz T
  have unit : (5 : ZMod 11) * (9*u) = u := by
    rw [← mul_assoc, show (5 : ZMod 11)*9 = 1 by decide, one_mul]
  apply residue_no_root (9*u)
  calc
    _ = 9^3 * (5^3 * scaled 3 (9*u)) := by
      rw [← mul_assoc, show (9 : ZMod 11)^3 * 5^3 = 1 by decide, one_mul]
    _ = 0 := by rw [← clear_at_five, unit, e, mul_zero]

public theorem integral_no_root (closed : IsIntegrallyClosed ℤ)
    [IsScalarTower ℤ ℚ K] (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (span : FourTerm (Rat.castHom K) z) (hx : IsIntegral ℤ x) : scaled z x ≠ 0 := by
  obtain ⟨a,b,c,d,e⟩ := five_integral closed σ h hz span hx
  exact scaled_no_root_of_word σ h hz (u := digits4 3 a b c d) ⟨a,b,c,d,e,rfl⟩

/-- The integrality premise concerns TWICE the putative generic root. -/
public theorem generic_no_root_of_integral (closed : IsIntegrallyClosed ℤ)
    [IsScalarTower ℤ ℚ K] (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (span : FourTerm (Rat.castHom K) z) (hx : IsIntegral ℤ (2*x)) : generic2 z x ≠ 0 := by
  intro he
  apply integral_no_root closed σ h hz span hx
  rw [scaled_at_double, he, mul_zero]

end BHP3CRT.Cubic
