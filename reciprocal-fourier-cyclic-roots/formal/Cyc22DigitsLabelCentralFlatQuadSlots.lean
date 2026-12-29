module

public import Cyc22DigitsLabelCentralFlatQuadInvert
public import Cyc22DigitsLabelCentralFlatJetTrain

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem head_apart (hy : Separated y) (i : Fin 3) : y.1 ≠ y.2 i :=
  fun h => hy.1 (h.symm ▸ in_sites y.2 i)

theorem live_head (q : C22ProjectiveRoot) (h : F) (hy : Separated y) (z : Four ℂ) :
    synth q (train4 q h y z) y.1 ≠ 0 ↔ z.1 ≠ 0 := by
  have hh := inverse4 q h y z y.1
  have hz (i : Fin 3) : y.2 i ≠ y.1 := (head_apart hy i).symm
  simp [act,hz] at hh
  have hn : (11 : ℂ) ≠ 0 := by norm_num
  constructor
  · intro hs e
    rw [e,mul_zero] at hh
    exact mul_ne_zero hs (capWave_ne q _) hh
  intro hs e
  rw [e,zero_mul] at hh
  exact mul_ne_zero hn hs hh.symm

theorem live_tail (q : C22ProjectiveRoot) (h : F) (hy : Separated y)
    (z : Four ℂ) (i : Fin 3) :
    synth q (train4 q h y z) (y.2 i) ≠ 0 ↔ z.2 i ≠ 0 := by
  have hh := inverse4 q h y z (y.2 i)
  rw [ite_eq_right (head_apart hy i),zero_mul,zero_add,← train_value q h y.2 z.2] at hh
  rw [mul_right_cancel₀ (capWave_ne q _) hh,placed_active q h hy.2]

theorem live_four (q : C22ProjectiveRoot) (h : F) (y : Quartet) (z : Four ℂ) :
    Within (positions y) (synth q (train4 q h y z)) := by
  intro x hx
  by_contra he
  have h₀ : y.1 ≠ x := fun e => he (Finset.mem_insert.mpr (.inl e.symm))
  have ht (i : Fin 3) : y.2 i ≠ x := fun e =>
    he (Finset.mem_insert.mpr (.inr (e ▸ in_sites y.2 i)))
  apply mul_ne_zero hx (capWave_ne q (h*x))
  rw [inverse4]
  simp [act,h₀,ht]

theorem live_any (q : C22ProjectiveRoot) (h : F) (hy : Separated y) (hz : z ≠ 0) :
    synth q (train4 q h y z) ≠ 0 := by
  intro he
  apply hz
  refine Prod.ext ?_ ?_
  · exact not_ne_iff.mp (fun h₀ => (live_head q h hy z).mpr h₀ (congrFun he _))
  funext i
  exact not_ne_iff.mp (fun hi => (live_tail q h hy z i).mpr hi (congrFun he _))

open Classical in
theorem live_count (q : C22ProjectiveRoot) (h : F) (hy : Separated y) (z : Four ℂ) :
    (live (synth q (train4 q h y z))).card =
      (activeSlots z.2).card + if z.1 = 0 then 0 else 1 := by
  classical
  let A := live (synth q (train4 q h y z))
  have he : A.erase y.1 = (activeSlots z.2).image y.2 := by
    ext x
    rw [Finset.mem_erase,Finset.mem_image]
    unfold A
    rw [live_mem]
    constructor
    · rintro ⟨hn,hx⟩
      have ht := (Finset.mem_insert.mp (live_four q h y z x hx)).resolve_left hn
      have hs : ∃ i, y.2 i = x := by
        simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with e|e|e
        · exact ⟨0,e.symm⟩
        · exact ⟨1,e.symm⟩
        exact ⟨2,e.symm⟩
      obtain ⟨i,rfl⟩ := hs
      exact ⟨i,slot_mem.mpr ((live_tail q h hy z i).mp hx),rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨(head_apart hy i).symm,(live_tail q h hy z i).mpr (slot_mem.mp hi)⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ (clean_inj hy.2)] at hc
  have hh : y.1 ∈ A ↔ z.1 ≠ 0 := live_mem.trans (live_head q h hy z)
  by_cases hz : z.1 = 0
  · rw [Finset.erase_eq_of_notMem (mt hh.mp (not_not.mpr hz))] at hc
    rw [ite_eq_left hz,add_zero]
    exact hc
  rw [ite_eq_right hz,← hc,Finset.card_erase_add_one (hh.mpr hz)]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
