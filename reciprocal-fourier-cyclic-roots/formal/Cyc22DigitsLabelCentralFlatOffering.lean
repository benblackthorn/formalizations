module

public import Cyc22DigitsLabelCentralFlatMarkedPulse
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Negation of the signal exactly on the chosen set. -/
@[expose] def tint (N : Keys) (M : Signal) (r : F) : ℂ := if r ∈ N then -M r else M r

/-- Weighted sum of waves at differences from the marked residue. -/
@[expose] def offer (q : C22ProjectiveRoot) (v : F) (L : Signal) (x : F) : ℂ :=
  ∑ r : F, L r * capWave q ((v-r)*x)

/-- Point mass at the marked residue minus a multiple of the signal. -/
@[expose] def restore (v : F) (L : Signal) (b τ : ℂ) (r : F) : ℂ :=
  (if r = v then τ else 0) - b * L r

/-- Wave sum of the sign-adjusted two-site pulse. -/
abbrev request (q : C22ProjectiveRoot) (N : Keys) (u v y z : F) :=
  offer q v (tint N (pulseAt q u y z))

theorem restore_eval (q : C22ProjectiveRoot) (v : F) (L : Signal) (b τ : ℂ) (x : F) :
    synth q (restore v L b τ) x * capWave q (v*x) = τ - b * offer q v L x := by
  rw [evaluate_synth,offer]
  have expand (a b c : ℂ) := sub_mul a b c
  simp only [restore,expand,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  have he :
      (∑ r : F, (if r = v then τ else 0) * capWave q ((v-r)*x)) = τ := by
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [ite_eq_left rfl,sub_self,zero_mul,capWave_zero,mul_one]
    · intro r _ hr
      rw [ite_eq_right hr,zero_mul]
  rw [he]

variable {q : C22ProjectiveRoot} {X N : Keys} {A B : Signal} {u v y z s t : F}

theorem restore_ft (w : MarkedChannels q X N u v y z A B)
    {b : ℂ} (hb : ∀ r, ft q B r = b * pulseAt q u y z r) :
    ∃ τ : ℂ, ft q A = restore v (tint N (pulseAt q u y z)) b τ := by
  refine ⟨ft q A v + b * tint N (pulseAt q u y z) v,?_⟩
  funext r
  rw [restore]
  by_cases hr : r = v
  · rw [hr,ite_eq_left rfl,add_sub_cancel_right]
  rw [ite_eq_right hr,zero_sub,tint]
  by_cases hn : r ∈ N
  · have hh := w.minus r (Finset.mem_insert.mpr (.inr hn))
    rw [ft_sub,Pi.sub_apply,hb,sub_eq_zero] at hh
    rw [ite_eq_left hn,mul_neg,neg_neg,hh]
  · have hh := w.plus r (Finset.mem_compl.mpr fun e =>
      hn ((Finset.mem_insert.mp e).resolve_left hr))
    rw [ft_add,Pi.add_apply,hb] at hh
    rw [ite_eq_right hn,eq_neg_of_add_eq_zero_left hh]

theorem omitted_offer (w : MarkedChannels q X N u v y z A B)
    {b τ : ℂ} (he : ft q A = restore v (tint N (pulseAt q u y z)) b τ)
    {x : F} (hx : x ∉ X) : τ = b * request q N u v y z x := by
  have h₀ : A x = 0 := not_ne_iff.mp fun hn => hx (w.left x hn)
  have h := restore_eval q v (tint N (pulseAt q u y z)) b τ x
  rw [← he,synth_ft,h₀,mul_zero,zero_mul] at h
  exact sub_eq_zero.mp h.symm

theorem request_eq (m : Marks u v N) (hyz : y ≠ z) (hst : s ≠ t)
    (w : MarkedChannels q ({s,t} : Keys)ᶜ N u v y z A B) :
    request q N u v y z s = request q N u v y z t := by
  have hx : (({s,t} : Keys)ᶜ).card ≤ 10 := by
    rw [Finset.card_compl,ZMod.card,Finset.card_pair hst]; decide
  obtain ⟨b,hn,hb⟩ := marked_pulse m w hyz hx
  obtain ⟨τ,hτ⟩ := restore_ft w hb
  apply mul_left_cancel₀ hn
  exact (omitted_offer w hτ (x := s) (by simp)).symm.trans
    (omitted_offer w hτ (x := t) (by simp))

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
