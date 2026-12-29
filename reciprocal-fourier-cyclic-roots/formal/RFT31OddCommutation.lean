module

public import RFT31OddForced

public section

noncomputable section
namespace RFT31.OddBanks

open CyclotomicBank

/-- Rational sign selected by the negation flag. -/
@[expose] def sign (neg : Bool) : ℚ := if neg then -1 else 1

/-- Scale all six independent odd coefficients. -/
@[expose] def times (t : ℚ) (x : Six) : Six :=
  ⟨t*x.a, t*x.b, t*x.c, t*x.d, t*x.e, t*x.f⟩

/- The i-th entry of divK is d_{i/K}; the inverses of 2,3,4,5
   in the nonzero residues mod 13 are -6,-4,-3,-5 respectively. -/
/-- Reindex the odd coefficients by division by two modulo thirteen. -/
@[expose] def div2 (x : Six) : Six := ⟨-x.f, x.a, -x.e, x.b, -x.d, x.c⟩
/-- Reindex the odd coefficients by division by three modulo thirteen. -/
@[expose] def div3 (x : Six) : Six := ⟨-x.d, x.e, x.a, -x.c, x.f, x.b⟩
/-- Reindex the odd coefficients by division by four modulo thirteen. -/
@[expose] def div4 (x : Six) : Six := ⟨-x.c, -x.f, x.d, x.a, -x.b, -x.e⟩
/-- Reindex the odd coefficients by division by five modulo thirteen. -/
@[expose] def div5 (x : Six) : Six := ⟨-x.e, x.c, -x.b, x.f, x.a, -x.d⟩

/-- Apply the four-input operation at each of the six positions. -/
@[expose] def blend (f : ℚ → ℚ → ℚ → ℚ → ℚ) (a b c d : Six) : Six :=
  ⟨f a.a b.a c.a d.a, f a.b b.b c.b d.b, f a.c b.c c.c d.c,
   f a.d b.d c.d d.d, f a.e b.e c.e d.e, f a.f b.f c.f d.f⟩

/-- First signed combination of odd coefficients for family 31. -/
@[expose] def mu31 (d : Six) : Six :=
  blend (fun a b c e => -2*a + b - c - e) d (div3 d) (div4 d) (div5 d)

/-- Second signed combination of odd coefficients for family 31. -/
@[expose] def nu31 (d : Six) : Six :=
  blend (fun a b c e => -2*a + b - c + e) (div2 d) (div3 d) (div4 d) (div5 d)

/-- First signed combination of odd coefficients for family 32. -/
@[expose] def mu32 (d : Six) : Six :=
  blend (fun a b c e => -a - b + c + e) d (div3 d) (div4 d) (div5 d)

/-- Second signed combination of odd coefficients for family 32. -/
@[expose] def nu32 (d : Six) : Six :=
  blend (fun a b c e => -a - b - c - e) d (div3 d) (div4 d) (div5 d)

/-- Two cross equations for the coefficient lists of family 31. -/
def Cross31 (e : ℚ) (m n : Six) : Prop :=
  -2*n.a - n.d + n.c + n.e = e * (2*m.f - m.d + m.c - m.e) ∧
  -2*n.b + n.e + n.f - n.c = e * (-2*m.a + m.e + m.f + m.c)

/-- Two cross equations for the coefficient lists of family 32. -/
def Cross32 (e : ℚ) (m n : Six) : Prop :=
  -n.a + n.d - n.c - n.e = e * (-m.a + m.d + m.c + m.e) ∧
  -n.b - n.e - n.f + n.c = e * (-m.b - m.e + m.f - m.c)

theorem commute31 (e : ℚ) (d : Six) :
    Cross31 e (mu31 d) (times e (nu31 d)) := by
  dsimp [Cross31, mu31, nu31, times, blend, div2, div3, div4, div5]
  constructor <;> ring

theorem commute32 (e : ℚ) (d : Six) :
    Cross32 e (mu32 d) (times e (nu32 d)) := by
  dsimp [Cross32, mu32, nu32, times, blend, div3, div4, div5]
  constructor <;> ring

private theorem killed31 {R c : ℚ} {m n : Six} {b : Bool}
    (f : Forced R c m n) (g : Cross31 (sign b) m n) : c = 0 := by
  obtain ⟨a, d⟩ := g
  rw [f.na, f.nd, f.nc, f.ne, f.mf, f.md, f.mc, f.me] at a
  rw [f.nb, f.ne, f.nf, f.nc, f.me, f.mf, f.mc] at d
  cases b <;> simp [sign] at a d <;>
    linarith only [a, d, f.spike]

private theorem killed32 {R c : ℚ} {m n : Six} {b : Bool}
    (f : Forced R c m n) (g : Cross32 (sign b) m n) : c = 0 := by
  obtain ⟨a, d⟩ := g
  rw [f.na, f.nd, f.nc, f.ne, f.md, f.mc, f.me] at a
  rw [f.nb, f.ne, f.nf, f.nc, f.mb, f.me, f.mf, f.mc] at d
  cases b <;> simp [sign] at a d <;>
    linarith only [a, d, f.spike]

theorem impossible31 {y : ℂ} (hy : IsPrimitiveRoot y 13)
    (d : Six) (b : Bool) (R : ℚ) {c : ℚ} (hc : c ≠ 0) :
    y * value y (lhs R (times (sign b) (nu31 d))) ≠
      value y (odd (mu31 d)) - c • (1 : ℂ) := by
  intro h
  exact hc (killed31 (forced hy h) (commute31 (sign b) d))

theorem impossible32 {y : ℂ} (hy : IsPrimitiveRoot y 13)
    (d : Six) (b : Bool) (R : ℚ) {c : ℚ} (hc : c ≠ 0) :
    y * value y (lhs R (times (sign b) (nu32 d))) ≠
      value y (odd (mu32 d)) - c • (1 : ℂ) := by
  intro h
  exact hc (killed32 (forced hy h) (commute32 (sign b) d))

end RFT31.OddBanks
