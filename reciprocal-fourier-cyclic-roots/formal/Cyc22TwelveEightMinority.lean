module

public import Cyc22TwelveEightParity
public import Cyc22PlaneModulation
public import Cyc22TwelveInversion
import Cyc22CanonicalGenericChannels

/-! The actual minority point contributes a nonzero scalar and the same positive primitive phase. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem phase_link (q : C22ProjectiveRoot) (v : F) : capWave q v = phase q v := by
  rw [capWave, phase, c22Actual_prime_root_at_12]

theorem signal_link (q : C22ProjectiveRoot) (A : Signal) (v : F) :
    signal q A v = ft q A v := by
  rw [signal, ft_wave]
  apply Finset.sum_congr rfl
  intro x _
  rw [phase_link, mul_comm v x]

theorem spike_read {B : Signal} {t : F} (w : Within {t} B)
    (q : C22ProjectiveRoot) (v : F) :
    ft q B v = B t * phase q (t * v) := by
  rw [← signal_link, signal]
  apply Finset.sum_eq_single
  · intro x _ nx
    have e : B x = 0 := by
      by_contra hn
      exact nx (Finset.mem_singleton.mp (w x hn))
    rw [e, zero_mul]
  · exact fun n => (n (Finset.mem_univ _)).elim

variable {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F} {A B : Signal}

theorem Frame.nonzero (fr : Frame U V X t h)
    (g : ChannelsAt q X {t} (keys V 0) (keys V 1) A B) : B ≠ 0 := by
  intro e
  subst B
  have z : Zeros (keys V 0 ∪ keys V 1) (ft q A) := by
    intro x hx
    rcases Finset.mem_union.mp hx with a | a
    · simpa only [add_zero] using g.plus x a
    · simpa only [sub_zero] using g.minus x a
  have bound : X.card ≤ (keys V 0 ∪ keys V 1).card := by
    rw [fr.size, fr.used, Finset.card_compl, ZMod.card, Finset.card_singleton]
    decide
  exact g.nontrivial ⟨prime_cut g.left z bound, rfl⟩

theorem Frame.scalar_ne (fr : Frame U V X t h)
    (g : ChannelsAt q X {t} (keys V 0) (keys V 1) A B) : Plane.shift q h B t ≠ 0 := by
  intro e
  apply Plane.shift_ne q h (fr.nonzero g)
  funext x
  by_contra hn
  have a : x = t := Finset.mem_singleton.mp (Plane.shift_within q h g.right x hn)
  subst x
  exact hn e

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
