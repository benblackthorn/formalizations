module

public import Cyc22TwelveSingleProduct
public import Cyc22TwelveSingleDelta
public import Cyc22TwelveSinglePhase

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

theorem shift_row (q : C22ProjectiveRoot) {s : K → ℂ} {k : K} {a d : ℂ}
    (hk : k ≠ 0) (hs : ∀ v, v ≠ 0 → s v = if v = -k then d else a * chi (v+k))
    (A B : ℂ) (x : K) :
    A * moment q s x + B * moment q s (x-1) =
      phase q (k*x) * (A * tauBlock q a d x + (B*phase q (-k)) * tauBlock q a d (x-1))
        - (A+B)*(a*chi k) := by
  rw [moment_shift q hk hs,moment_shift q hk hs,
    show k*(x-1) = k*x+(-k) by ring,phase_add]
  unfold tauBlock
  ring

theorem shift_line (q : C22ProjectiveRoot) {C : Finset K} {s : K → ℂ}
    {k : K} {a d A B D : ℂ} (hC : C.card = 4) (hk : k ≠ 0)
    (hs : ∀ v, v ≠ 0 → s v = if v = -k then d else a * chi (v+k))
    (hw : ∀ x ∈ C, A * moment q s x + B * moment q s (x-1) = D) :
    ∀ x ∈ C, A * tauBlock q a d x + (B*phase q (-k)) * tauBlock q a d (x-1) = 0 := by
  let R := D + (A+B)*(a*chi k)
  let E := B * phase q (-k)
  have he (x : K) (hx : x ∈ C) :
      A * tauBlock q a d x + E * tauBlock q a d (x-1) = R * phase q ((-k)*x) := by
    have h := hw x hx
    rw [shift_row q hk hs] at h
    apply mul_left_cancel₀ (phase_ne q (k*x))
    rw [mul_left_comm (phase q (k*x)) R,← phase_add,
      show k*x+(-k)*x = 0 by ring,phase_zero,mul_one]
    exact sub_eq_iff_eq_add.mp h
  have hz : R = 0 := by
    refine phase_kill q hC (neg_ne_zero.mpr hk)
      (A:= A*(a*tau q)) (B:= E*(a*tau q)) (D:=(A+E)*d) ?_
    intro x hx
    rw [← he x hx]
    unfold tauBlock
    ring
  intro x hx
  exact (he x hx).trans (by rw [hz,zero_mul])

theorem shifted_iff (q : C22ProjectiveRoot) {C : Finset K} {s : K → ℂ}
    {k : K} {a d : ℂ} (hC : C.card = 4) (hk : k ≠ 0)
    (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1)
    (hs : ∀ v, v ≠ 0 → s v = if v = -k then d else a * chi (v+k)) :
    Four q C s ↔ C = agree := by
  constructor
  · rintro ⟨A,B,D,hn,h⟩
    have he := shift_line q hC hk hs h
    have hB : B ≠ 0 := by
      intro hb
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hC]; decide)
      have hh := he x hx
      rw [hb,zero_mul,zero_mul,add_zero] at hh
      exact (mul_ne_zero (hn.resolve_right (not_not.mpr hb)) (block_ne q ha hd x)) hh
    have hE := mul_ne_zero hB (phase_ne q (-k))
    have hA : A ≠ 0 := by
      intro h0
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hC]; decide)
      have hh := he x hx
      rw [h0,zero_mul,zero_add] at hh
      exact (mul_ne_zero hE (block_ne q ha hd (x-1))) hh
    exact equal_only q hC ha hd (Or.inl hA) he
  · rintro rfl
    refine ⟨1,-phase q k,-((1 + -phase q k)*(a*chi k)),Or.inl one_ne_zero,?_⟩
    intro x hx
    have hc : chi x = chi (x-1) := congrArg up (agree_mem.mp hx)
    have hp : -phase q k * phase q (-k) = -1 := by
      rw [neg_mul,← phase_add,add_neg_cancel,phase_zero]
    rw [shift_row q hk hs,hp]
    unfold tauBlock
    rw [hc]
    ring

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
