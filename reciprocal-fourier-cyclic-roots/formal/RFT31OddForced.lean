module

public import RFT31BankShift
public import Mathlib.Data.Fin.VecNotation

public section

noncomputable section
namespace RFT31.OddBanks

open CyclotomicBank

/-- Coordinates at indices 1 through 6, extended by oddness. -/
structure Six where
  /-- Odd coefficient at residue one. -/
  a : ℚ
  /-- Odd coefficient at residue two. -/
  b : ℚ
  /-- Odd coefficient at residue three. -/
  c : ℚ
  /-- Odd coefficient at residue four. -/
  d : ℚ
  /-- Odd coefficient at residue five. -/
  e : ℚ
  /-- Odd coefficient at residue six. -/
  f : ℚ

/-- Extend six rational coefficients by odd symmetry modulo thirteen. -/
@[expose] def odd (m : Six) : Bank :=
  ![0, m.a, m.b, m.c, m.d, m.e, m.f, -m.f, -m.e, -m.d, -m.c, -m.b, -m.a]

/-- Coefficients of Rχ - n. Here n already includes the sign ε. -/
@[expose] def lhs (R : ℚ) (n : Six) : Bank :=
  ![0, R - n.a, -R - n.b, R - n.c, R - n.d, -R - n.e, -R - n.f,
    -R + n.f, -R + n.e, R + n.d, R + n.c, -R + n.b, R + n.a]

/-- Prescribed spike and list coefficients in terms of the scale and first entry. -/
structure Forced (R c : ℚ) (m n : Six) : Prop where
  spike : c = -13 * m.a
  mb : m.b = 2 * R - 11 * m.a
  mc : m.c = -2 * R + 3 * m.a
  md : m.d = 4 * R - 9 * m.a
  me : m.e = 5 * m.a
  mf : m.f = 2 * R - 7 * m.a
  na : n.a = -R + 12 * m.a
  nb : n.b = R - 2 * m.a
  nc : n.c = -3 * R + 10 * m.a
  nd : n.d = R - 4 * m.a
  ne : n.e = -3 * R + 8 * m.a
  nf : n.f = R - 6 * m.a

theorem forced {y : ℂ} (hy : IsPrimitiveRoot y 13) {R c : ℚ} {m n : Six}
    (eq : y * value y (lhs R n) = value y (odd m) - c • (1 : ℂ)) :
    Forced R c m n := by
  have h := shift_compare hy (a := lhs R n) (b := odd m) (c := c) eq
  have e1 : R - n.a - (m.b - 0) = 0 - (m.a - 0) := h 1
  have e2 : -R - n.b - (m.c - 0) = 0 - (m.a - 0) := h 2
  have e3 : R - n.c - (m.d - 0) = 0 - (m.a - 0) := h 3
  have e4 : R - n.d - (m.e - 0) = 0 - (m.a - 0) := h 4
  have e5 : -R - n.e - (m.f - 0) = 0 - (m.a - 0) := h 5
  have e6 : -R - n.f - (-m.f - 0) = 0 - (m.a - 0) := h 6
  have e7 : -R + n.f - (-m.e - 0) = 0 - (m.a - 0) := h 7
  have e8 : -R + n.e - (-m.d - 0) = 0 - (m.a - 0) := h 8
  have e9 : R + n.d - (-m.c - 0) = 0 - (m.a - 0) := h 9
  have e10 : R + n.c - (-m.b - 0) = 0 - (m.a - 0) := h 10
  have e11 : -R + n.b - (-m.a - 0) = 0 - (m.a - 0) := h 11
  have e12 : R + n.a - (0 - c) = 0 - (m.a - 0) := h 12
  have hc : c = -13 * m.a := by
    linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10 + e11 + e12
  have mb : m.b = 2 * R - 11 * m.a := by linarith only [e1, e12, hc]
  have mc : m.c = -2 * R + 3 * m.a := by linarith only [e2, e11]
  have md : m.d = 4 * R - 9 * m.a := by linarith only [e3, e10, mb]
  have me : m.e = 5 * m.a := by linarith only [e4, e9, mc]
  have mf : m.f = 2 * R - 7 * m.a := by linarith only [e5, e8, md]
  refine ⟨hc, mb, mc, md, me, mf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [e12, hc]
  · linarith only [e11]
  · linarith only [e10, mb]
  · linarith only [e9, mc]
  · linarith only [e8, md]
  · linarith only [e7, me]

end RFT31.OddBanks
