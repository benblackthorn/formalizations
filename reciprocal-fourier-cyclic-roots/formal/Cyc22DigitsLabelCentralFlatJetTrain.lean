module

public import Cyc22DigitsLabelCentralFlatJetDriveRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) (h : F) {y : Labels} {b : Vec ℂ}

theorem clean_inj (hy : Clean y) : Function.Injective y := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hy.1,hy.2.1,hy.2.2,hy.1.symm,hy.2.1.symm,hy.2.2.symm]

theorem placed_slot (hy : Clean y) (b : Vec ℂ) (i : Fin 3) :
    synth q (train q h y b) (y i) * capWave q (h*y i) = 11 * b i := by
  rw [train_value,act]
  fin_cases i <;> simp [hy.1,hy.2.1,hy.2.2,hy.1.symm,hy.2.1.symm,hy.2.2.symm]

theorem placed_active (hy : Clean y) (b : Vec ℂ) (i : Fin 3) :
    synth q (train q h y b) (y i) ≠ 0 ↔ b i ≠ 0 := by
  have ha := placed_slot q h hy b i
  have hn : (11 : ℂ) ≠ 0 := by norm_num
  constructor
  · intro hs e
    rw [e,mul_zero] at ha
    exact mul_ne_zero hs (capWave_ne q _) ha
  · intro hb e
    rw [e,zero_mul] at ha
    exact mul_ne_zero hn hb ha.symm

theorem train_active (hy : Clean y) (hb : b ≠ 0) : synth q (train q h y b) ≠ 0 := by
  intro e
  apply hb
  funext i
  by_contra hi
  exact (placed_active q h hy b i).mpr hi (congrFun e _)

theorem train_support (y : Labels) (b : Vec ℂ) :
    Within (Sites y) (synth q (train q h y b)) := by
  intro x hx
  by_contra hh
  have hs (i : Fin 3) : y i ≠ x := fun e => hh (e ▸ in_sites y i)
  apply mul_ne_zero hx (capWave_ne q (h*x))
  rw [train_value]
  simp [act,hs]

/-- Positions carrying nonzero complex coordinates. -/
@[expose] def activeSlots (b : Vec ℂ) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i => b i ≠ 0

theorem slot_mem {i : Fin 3} : i ∈ activeSlots b ↔ b i ≠ 0 := by
  classical
  simp only [activeSlots,Finset.mem_filter,Finset.mem_univ,true_and]

theorem train_live (hy : Clean y) (b : Vec ℂ) :
    live (synth q (train q h y b)) = (activeSlots b).image y := by
  ext x
  rw [live_mem,Finset.mem_image]
  constructor
  · intro hx
    have hs := train_support q h y b x hx
    have he : ∃ i, y i = x := by
      simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with e|e|e
      · exact ⟨0,e.symm⟩
      · exact ⟨1,e.symm⟩
      · exact ⟨2,e.symm⟩
    obtain ⟨i,rfl⟩ := he
    exact ⟨i,slot_mem.mpr ((placed_active q h hy b i).mp hx),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact (placed_active q h hy b i).mpr (slot_mem.mp hi)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
