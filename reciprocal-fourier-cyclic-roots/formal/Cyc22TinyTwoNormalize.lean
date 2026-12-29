module

public import Cyc22TinyTwoReject

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

variable {L : Type} [Field L] {w : L}

/-- Frequency j+k on the physical positive layer becomes j. -/
@[expose] def moveMask (p : F → Bool) (k j : F) : Bool := p (j+k)

/-- Three-term character transform on the selected input positions. -/
@[expose] def wave3 (w : L) (a b c : F) (x : F → L) (j : F) : L :=
  power w (j*a) * x a + power w (j*b) * x b + power w (j*c) * x c

/-- Three input weights modulated by the specified frequency. -/
@[expose] def weights (w : L) (a b c k : F) (x : F → L) (i : Fin 3) : L :=
  let u := if i=0 then a else if i=1 then b else c
  power w (k*u) * x u

/-- Doubled three-term transform summed with inverse phases over the selected keys. -/
@[expose] def observed (w : L) (p : F → Bool) (a b c : F) (x : F → L) (l : F) : L :=
  ∑ j : F, if p j then power w (-(l*j)) * (2 * wave3 w a b c x j) else 0

private theorem term (per : w^11 = 1) (j k l u : F) (s : L) :
    power w (k*l) * (power w (-(l*(j+k))) * (power w ((j+k)*u) * s)) =
    power w ((u-l)*j) * (power w (k*u) * s) := by
  calc
    _ = power w (k*l + -(l*(j+k)) + (j+k)*u) * s := by
      rw [Orbit.plus w per,Orbit.plus w per]
      ring
    _ = power w ((u-l)*j + k*u) * s := by
      rw [show k*l + -(l*(j+k)) + (j+k)*u = (u-l)*j + k*u by ring]
    _ = _ := by rw [Orbit.plus w per]; ring

theorem normalize (per : w^11 = 1) (p : F → Bool) (a b c k : F) (x : F → L) (l : F) :
    power w (k*l) * observed w p a b c x l =
      2 * moment w (moveMask p k) a b c (weights w a b c k x) l := by
  unfold observed
  rw [← Equiv.sum_comp (Orbit.move k)
    (fun j => if p j then power w (-(l*j)) * (2 * wave3 w a b c x j) else 0)]
  unfold moment value
  simp only [Finset.sum_mul,mul_add,Finset.mul_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change power w (k*l) * (if p (j+k) then power w (-(l*(j+k))) *
    (2 * wave3 w a b c x (j+k)) else 0) = _
  cases h : p (j+k) with
  | false => simp [moveMask,h]
  | true =>
    simp [moveMask,h]
    have distribute (d e u v t : L) :
        d * (e * (2 * (u+v+t))) = 2 * (d*(e*u)) + 2 * (d*(e*v)) + 2 * (d*(e*t)) := by ring
    unfold wave3
    rw [distribute,term per,term per,term per]
    simp [weights]

theorem modulated [CharZero L] (per : w^11 = 1) (live : w ≠ 1)
    {p : F → Bool} {a b c k : F} {x : F → L} {H : F → Prop}
    (na : x a ≠ 0) (vacant : wave3 w a b c x k = 0)
    (solo : observed w p a b c x a = 11 * x a)
    (holes : ∀ l, H l → observed w p a b c x l = 0) :
    Equations w (moveMask p k) a b c (weights w a b c k x) H := by
  refine ⟨per,live,?_,?_,?_,?_⟩
  · have nz : power w (k*a) ≠ 0 := by
      intro gone
      have hit := Orbit.plus w per (k*a) (-(k*a))
      rw [add_neg_cancel,gone,zero_mul] at hit
      rw [power,show (0 : F).val = 0 by decide,pow_zero] at hit
      exact one_ne_zero hit
    simpa [weights] using mul_ne_zero nz na
  · simpa [wave3,weights] using vacant
  · rw [← normalize per,solo]
    simp [weights]; ring
  · intro l hl
    have hit := normalize per p a b c k x l
    rw [holes l hl,mul_zero] at hit
    have two : (2 : L) ≠ 0 := by
      intro h
      have clash : ((2 : ℤ) : L) = ((0 : ℤ) : L) := by
        simp only [Int.cast_ofNat,Int.cast_zero]
        exact h
      exact (show (2 : ℤ) ≠ 0 by decide) (Int.cast_injective clash)
    exact (mul_eq_zero.mp hit.symm).resolve_left two

end Cyc22Tiny11.TwoHits
end
