module

public import Cyc22PaleySevenFiveScale
public import Cyc22PaleyBandSixUpperEntrance
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

/-- Original key = s + normalized key times d. The inverse used
for physical column frequencies is contragredient, not the same map. -/
@[expose] def peel (s d : F) (M : Keys) := M.image fun x => (x-s)*d⁻¹
/-- Frequencies recentered and multiplied by the specified step. -/
@[expose] def tone (k d : F) (P : Keys) := P.image fun y => (y-k)*d

theorem undo (s : F) {d : F} (hd : d ≠ 0) (M : Keys) :
    arcs s d (peel s d M) = M := by
  have e : (fun x : F => s+x*d) ∘ (fun x : F => (x-s)*d⁻¹) = id := by
    funext x
    simp only [Function.comp_apply,id_eq,mul_assoc,inv_mul_cancel₀ hd,mul_one]
    ring
  rw [peel,arcs,Finset.image_image,e,Finset.image_id]

theorem untone (k : F) {d : F} (hd : d ≠ 0) (P : Keys) :
    arcs k d⁻¹ (tone k d P) = P := by
  have e : tone k d P = peel k d⁻¹ P := by rw [peel,inv_inv,tone]
  rw [e,undo k (inv_ne_zero hd)]

theorem peel_size (s : F) {d : F} (hd : d ≠ 0) (M : Keys) :
    (peel s d M).card = M.card := by
  exact (arc_card s hd _).symm.trans (congrArg Finset.card (undo s hd M))

theorem tone_size (k : F) {d : F} (hd : d ≠ 0) (P : Keys) :
    (tone k d P).card = P.card := by
  exact (arc_card k (inv_ne_zero hd) _).symm.trans (congrArg Finset.card (untone k hd P))

theorem tone_separate (k : F) {d : F} (hd : d ≠ 0) {P N : Keys}
    (h : Disjoint P N) : Disjoint (tone k d P) (tone k d N) := by
  apply Finset.disjoint_left.mpr
  intro x hp hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hn
  have he : j = i := by
    simpa only [sub_add_cancel] using congrArg (fun a : F => a+k) (mul_right_cancel₀ hd e)
  exact Finset.disjoint_left.mp h hi (he ▸ hj)

/-- Signal pulled back by an affine map with the center frequency restored. -/
@[expose] def rebase :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide.pull

theorem phase (q : C22ProjectiveRoot) (s k : F) {d : F} (hd : d ≠ 0) (A : Signal)
    (y : F) :
    ft q (rebase q s d k A) ((y-k)*d) * capWave q ((y-k)*s) = ft q A y := by
  let e : F ≃ F :=
    ⟨fun x => s+x*d,fun x => (x-s)*d⁻¹,
      fun x => by simp only [add_sub_cancel_left,mul_assoc,mul_inv_cancel₀ hd,mul_one],
      fun x => by simp only [mul_assoc,inv_mul_cancel₀ hd,mul_one]; ring⟩
  rw [ft_wave,ft_wave,Finset.sum_mul,
    ← Equiv.sum_comp e (fun x : F => A x * capWave q (y*x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change A (s+x*d) * capWave q (k*(s+x*d)) * capWave q ((y-k)*d*x) *
    capWave q ((y-k)*s) = A (s+x*d) * capWave q (y*(s+x*d))
  rw [mul_assoc,mul_assoc,← capWave_add,← capWave_add]
  rw [show k*(s+x*d)+((y-k)*d*x+(y-k)*s) = y*(s+x*d) by ring]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
