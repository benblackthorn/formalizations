module

public import RFT31IncidenceStatement
public import RFT31ShortRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

omit [NeZero n] in
theorem fixed_torsion (hv : fixedOrder v C) : torsion v :=
  fun j => isOfFinOrder_iff_pow_eq_one.mpr ⟨C, hv.1, hv.2 j⟩

theorem quotient_order {a b : ℂ} (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    IsOfFinOrder (a / b) := by
  obtain ⟨r, hr, hu⟩ := ha.exists_pow_eq_one
  obtain ⟨s, hs, hv⟩ := hb.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨r * s, Nat.mul_pos hr hs, ?_⟩
  rw [div_pow, pow_mul, hu, one_pow, Nat.mul_comm r, pow_mul, hv, one_pow, div_one]

omit [NeZero n] in
theorem phase_torsion (hx : torsion x) (hv : torsion v) (h : ZMod n) (d : ℕ)
    (i : Occ n d) : IsOfFinOrder (phase x v h d i) := by
  rcases i with j | j | j
  · exact quotient_order (hx _) (hx _)
  · exact quotient_order (hv _) (hv _)
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow 1⟩

theorem slots (n d : ℕ) [NeZero n] :
    (Finset.univ : Finset (Occ n d)).card = 2 * n + d := by
  simp [Occ, Fintype.card_sum, ZMod.card, two_mul, add_assoc]

theorem lag_grouped (hx : torsion x) (hv : torsion v) (hr : relation x v d)
    (h : ZMod n) (hh : h ≠ 0) :
    grouped Finset.univ (coeff n d) (phase x v h d) (boundPrime n d) :=
  grouped_by_multiple (captures_primorial (slots n d).le)
    (fun i _ => phase_torsion hx hv h d i) (hr h hh)

theorem raise_power {a b : ℂ} {m k : ℕ} (h : a ^ m = b ^ m) (hd : m ∣ k) :
    a ^ k = b ^ k := by
  obtain ⟨r, rfl⟩ := hd
  rw [pow_mul, pow_mul, h]

omit [NeZero n] in
theorem fixed_power (hv : fixedOrder v C) (j : ZMod n) (d : ℕ) :
    v j ^ multiplier n d C = 1 := by
  have h : v j ^ C = (1 : ℂ) ^ C := (hv.2 j).trans (one_pow C).symm
  exact (raise_power h (Nat.dvd_lcm_left C (boundPrime n d))).trans (one_pow _)

omit [NeZero n] in
theorem agree_power (r : Constraint x v d) (C : ℕ) :
    phase x v r.h d r.i ^ multiplier n d C = phase x v r.h d r.j ^ multiplier n d C :=
  raise_power r.agree (Nat.dvd_lcm_right C (boundPrime n d))

theorem multiplier_pos (n d C : ℕ) (hc : 0 < C) : 0 < multiplier n d C :=
  Nat.lcm_pos hc (primorial_pos _)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
