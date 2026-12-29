module

public import Cyc22PaleySixFieldSkew
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem rows_injective : Function.Injective rowMask := by
  rintro ⟨k,i⟩ ⟨p,j⟩ h
  have he := congrArg (fun U => keys U 0) h
  simp only [rowMask,pack_even] at he
  obtain ⟨hk,hl⟩ := x_unique (step_ne i) (step_ne j) he
  exact Prod.ext hk (step_inj _ _ hl)

theorem cols_injective : Function.Injective colMask := by
  rintro ⟨w,i,b⟩ ⟨z,j,c⟩ h
  have he := congrArg (fun V => keys V 0) h
  have ho := congrArg (fun V => keys V 1) h
  cases b <;> cases c <;> simp only [colMask,pack_even,pack_odd] at he ho
  · obtain ⟨hw,hi⟩ := four_wings_unique (z := w) (w := z) (i := i) (j := j) ho
    rw [hw,hi]
  · have hk := congrArg Finset.card he
    rw [long_size w (four_ray_ne i),short_size z j] at hk
    exact ((by decide : (5:ℕ) ≠ 2) hk).elim
  · have hk := congrArg Finset.card he
    rw [short_size w i,long_size z (four_ray_ne j)] at hk
    exact ((by decide : (2:ℕ) ≠ 5) hk).elim
  · obtain ⟨hw,hi⟩ := four_wings_unique (z := w) (w := z) (i := i) (j := j) he
    rw [hw,hi]

theorem injective : Function.Injective label := by
  intro a b h
  exact Prod.ext (rows_injective (congrArg Prod.fst h)) (cols_injective (congrArg Prod.snd h))

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
