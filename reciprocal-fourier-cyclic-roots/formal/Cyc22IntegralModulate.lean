module

public import Cyc22IntegralTracks
public import Cyc22CapChannels
public import Cyc22CenteredInversion

/-! Modulate by the physical double; the two signs and the root are unchanged. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

/-- Signal multiplied by the wave at the specified displacement. -/
@[expose] noncomputable def modulate (q : C22ProjectiveRoot) (d : F) (A : Signal) :
    Signal := fun x => A x * capWave q (d * x)

theorem within_modulate (q : C22ProjectiveRoot) (d : F) {A : Signal} {U : Keys}
    (h : Within U A) : Within U (modulate q d A) := by
  intro x hx
  refine h x (fun e => hx ?_)
  rw [modulate, e, zero_mul]

theorem modulate_zero {q : C22ProjectiveRoot} {d : F} {A : Signal}
    (h : modulate q d A = 0) : A = 0 := by
  funext x
  have e : A x * capWave q (d * x) = 0 := congrFun h x
  exact (mul_eq_zero.mp e).resolve_right (capWave_ne q _)

theorem ft_modulate (q : C22ProjectiveRoot) (d : F) (A : Signal) (y : F) :
    ft q (modulate q d A) y = ft q A (y + d) := by
  rw [ft_wave, ft_wave]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [modulate, mul_assoc, ← capWave_add, add_mul, add_comm (d * x)]

variable {q : C22ProjectiveRoot} {U V C D : Keys} {Q : Quad} {d : F} {A B : Signal}

theorem shared_zero (h : ChannelsAt q U V C D A B) (r : Tracks Q C D d) :
    ft q (modulate q d A) 0 = 0 ∧ ft q (modulate q d B) 0 = 0 := by
  have hp := h.plus d r.intersection.1
  have hm := h.minus d r.intersection.2
  rw [Seed.fourier_add] at hp
  rw [Seed.fourier_sub, sub_eq_zero] at hm
  rw [hm, ← two_mul] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left (by norm_num)
  rw [ft_modulate, ft_modulate, zero_add, hm]
  exact ⟨hz, hz⟩

theorem signed_zero (h : ChannelsAt q U V C D A B) (r : Tracks Q C D d) (s : Side) :
    ft q (modulate q d A) (Q.site s) + (sign s : ℂ) * ft q (modulate q d B) (Q.site s) =
      0 := by
  rw [ft_modulate, ft_modulate]
  cases s with
  | inl i =>
    have e := h.plus (Q.plus i + d) ((r.left _).mpr (Or.inr ⟨i, rfl⟩))
    rw [Seed.fourier_add] at e
    change ft q A (Q.plus i + d) + ((1 : ℤ) : ℂ) * ft q B (Q.plus i + d) = 0
    rw [Int.cast_one, one_mul]
    exact e
  | inr i =>
    have e := h.minus (Q.minus i + d) ((r.right _).mpr (Or.inr ⟨i, rfl⟩))
    rw [Seed.fourier_sub] at e
    change ft q A (Q.minus i + d) + ((-1 : ℤ) : ℂ) * ft q B (Q.minus i + d) = 0
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
    exact e

theorem oriented_dependence (h : ChannelsAt q U V C D A B) (r : Tracks Q C D d)
    (hu : U.card = 6) (hv : V.card = 3) (u : IntegralDual U) (v : IntegralDual V) :
    (ordered u v Q).dependent q := by
  obtain ⟨h₀, h₁⟩ := shared_zero h r
  have ha := within_modulate q d h.left
  have hb := within_modulate q d h.right
  have hn : ¬ (modulate q d A = 0 ∧ modulate q d B = 0) :=
    fun z => h.nontrivial ⟨modulate_zero z.1, modulate_zero z.2⟩
  refine ⟨_, _, stock_live q u v hu hv ha hb h₀ h₁ hn, ?_⟩
  intro s
  rw [stock_pair q u v hu hv Q s ha hb h₀ h₁, signed_zero h r, mul_zero]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
