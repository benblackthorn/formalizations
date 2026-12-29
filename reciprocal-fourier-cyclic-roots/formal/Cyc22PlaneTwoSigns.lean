module

public import Cyc22PlaneModulation

/-! Both ordered physical vanishing equations are equivalent to one punctured signed law. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_sum
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_difference

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Displaced relation, with the actual column parity bit. -/
abbrev SignedAt (q : C22ProjectiveRoot) (ε : Bool) (A B : Signal) : Prop :=
  ∀ t : F, t ≠ 0 → ft q A t = spin ε * signWave t * ft q B t

theorem actual_law {q : C22ProjectiveRoot} {X Y : Keys} {A B : Signal}
    {h : F} {ε : Bool} (g : ChannelsAt q X Y (keys (columns h ε) 0)
      (keys (columns h ε) 1) A B) :
    SignedAt q ε (shift q h A) (shift q h B) := by
  intro t ht
  rw [shift_read, shift_read]
  obtain ⟨e, o⟩ := columns_read h ε
  have hw : t + h ∈ paint h (-mark ε) ∪ paint h (mark ε) := by
    rw [union_hole h (mark_sign ε), Finset.mem_compl, Finset.mem_singleton]
    exact fun eq => ht (add_right_cancel (eq.trans (zero_add h).symm))
  rcases Finset.mem_union.mp hw with p | p
  · have hn := color.mp p
    rw [add_sub_cancel_right] at hn
    have hz := g.plus (t + h) (e.symm ▸ p)
    rw [ft_sum] at hz
    rw [negative_tone hn, neg_one_mul]
    exact eq_neg_of_add_eq_zero_left hz
  · have hn := color.mp p
    rw [add_sub_cancel_right] at hn
    have hz := g.minus (t + h) (o.symm ▸ p)
    rw [ft_difference] at hz
    rw [positive_tone hn, one_mul]
    exact sub_eq_zero.mp hz

theorem actual_pair {q : C22ProjectiveRoot} {X Y : Keys} {A B : Signal}
    {ε : Bool} (h : F) (w : Within X A) (u : Within Y B) (hb : B ≠ 0)
    (s : SignedAt q ε A B) :
    ChannelsAt q X Y (keys (columns h ε) 0) (keys (columns h ε) 1)
      (shift q (-h) A) (shift q (-h) B) := by
  obtain ⟨e, o⟩ := columns_read h ε
  refine ⟨shift_within q _ w, shift_within q _ u, ?_, ?_,
    fun t => shift_ne q _ hb t.2⟩
  · intro x hx
    rw [e, color] at hx
    have xn : x - h ≠ 0 := by
      intro z
      rw [z, zero_pow (by decide : 5 ≠ 0)] at hx
      exact (neg_ne_zero.mpr (sign_ne (mark_sign ε)).1) hx.symm
    rw [ft_sum, shift_read, shift_read, ← sub_eq_add_neg, s _ xn, negative_tone hx,
      neg_one_mul, neg_add_cancel]
  · intro x hx
    rw [o, color] at hx
    have xn : x - h ≠ 0 := by
      intro z
      rw [z, zero_pow (by decide : 5 ≠ 0)] at hx
      exact (sign_ne (mark_sign ε)).1 hx.symm
    rw [ft_difference, shift_read, shift_read, ← sub_eq_add_neg, s _ xn, positive_tone hx,
      one_mul, sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
