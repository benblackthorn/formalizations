module

public import RFT31A31Need

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- One polynomial, including a possible zero quadratic coefficient. -/
@[expose] def root31 (a b c t : ℂ) : Prop := a*t^2+b*t+c = 0

/-- Coefficients are chosen once, BEFORE any of the allowed powers.
Here s is the offset, so the exponent tested is 1+s. -/
@[expose] def fixed31 (n : ℕ) (v : ℂ) : Prop :=
  ∃ a b c : ℂ, b ≠ 0 ∧ root31 a b c v ∧
    ∀ s : ℕ, 39 ∣ s → Nat.Coprime (1+s) n → root31 a b c (v^(1+s))

private theorem chord31 {a b c x y : ℂ} (ex : root31 a b c x)
    (ey : root31 a b c y) (hxy : x ≠ y) : a*(x+y)+b=0 := by
  unfold root31 at ex ey
  have h : (x-y)*(a*(x+y)+b) = 0 := by linear_combination ex - ey
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)

theorem no_triangle31 {a b c x y z : ℂ} (hb : b ≠ 0)
    (ex : root31 a b c x) (ey : root31 a b c y) (ez : root31 a b c z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have p := chord31 ex ey hxy
  have q := chord31 ex ez hxz
  have h : (y-z)*a=0 := by linear_combination p-q
  have e := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hyz)
  apply hb
  linear_combination p - (x+y)*e

/-- For p=2 the two powers have equal squares. Two roots suffice. -/
theorem no_opposite31 {a b c x w : ℂ} (hb : b ≠ 0) (hx : x ≠ 0)
    (hw : w ≠ 1) (h2 : w^2 = 1)
    (ex : root31 a b c x) (ey : root31 a b c (x*w)) : False := by
  have hn : x*w ≠ x := by
    intro e
    exact hw (mul_left_cancel₀ hx (e.trans (mul_one x).symm))
  unfold root31 at ex ey
  have h : (x*w-x)*b = 0 := by linear_combination ey - ex - a*x^2*h2
  exact hb ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))

theorem from_phase31 {A D M C v : ℂ} (hv : v ≠ 0)
    (h : A + D*(M + (v*C - v⁻¹*star C)) = 0) :
    root31 (D*C) (A+D*M) (-(D*star C)) v := by
  unfold root31
  linear_combination v*h + (D*star C)*(mul_inv_cancel₀ hv)

end RFT31.OriginalSix.Pilot
