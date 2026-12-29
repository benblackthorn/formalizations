module

public import Cyc22ReversePaleyIntegral

/-! Integer-valued tests and exact prices on all but one marked site. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- The weights annihilate the given integral test vector. -/
@[expose] def Silent (w : Signal) (f : F → ℤ) : Prop :=
  price w (fun e => (f e : ℂ)) = 0

variable {q : C22ProjectiveRoot} {k : F} {E D : Keys} {w : Signal}

theorem SignedWord.flat (h : SignedWord q k E D w) (n : ℤ) :
    Silent w (fun _ => n) := by
  have hm : ∑ e : F, w e = 0 := by simpa [price] using h.mass
  simp only [Silent,price,← Finset.sum_mul,hm,zero_mul]

theorem SignedWord.entry (h : SignedWord q k E D w) {t : F} (ht : t ∈ D) :
    Silent w (fun e => word e t) := h.sign t ht

theorem Silent.diff {f g : F → ℤ} (hf : Silent w f) (hg : Silent w g) :
    Silent w (fun e => f e - g e) := by
  simp only [Silent,price,Int.cast_sub,mul_sub,Finset.sum_sub_distrib] at hf hg ⊢
  rw [hf,hg,sub_zero]

theorem Silent.times {f : F → ℤ} (hf : Silent w f) (d : ℤ) :
    Silent w (fun e => d * f e) := by
  unfold Silent price at hf ⊢
  rw [← mul_zero (d : ℂ),← hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Int.cast_mul]
  ring

theorem Silent.spike {u x : F} {f : F → ℤ} {d : ℤ} (hf : Silent w f)
    (hw : Within E w) (hx : x ≠ u)
    (hs : ∀ e ∈ E, e ≠ u → f e = if e=x then d else 0) :
    (d : ℂ)*w x = w u * ((-f u : ℤ) : ℂ) := by
  have j (e : F) :
      w e * (f e : ℂ) =
        (if e=x then w x * (d : ℂ) else 0) +
        (if e=u then w u * (f u : ℂ) else 0) := by
    by_cases he : e = u
    · subst e
      simp [hx.symm]
    by_cases ha : e ∈ E
    · rw [hs e ha he,ite_eq_right he,add_zero]
      by_cases hb : e=x <;> simp [hb]
    have hz : w e = 0 := by
      by_contra h
      exact ha (hw e h)
    by_cases hb : e=x
    · subst e
      simp [hz,he]
    simp [hz,he,hb]
  have hm := hf
  unfold Silent price at hm
  have eq := Finset.sum_congr (rfl : (Finset.univ : Keys) = _)
    (fun e _ => j e)
  change (∑ e, w e * (f e : ℂ)) = 0 at hm
  rw [eq,Finset.sum_add_distrib] at hm
  simp at hm
  rw [mul_comm,Int.cast_neg,mul_neg]
  exact eq_neg_of_add_eq_zero_left hm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
