module

public import Order25GapPairTests
import Order25GapPairPhysical
import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod

public section

/- The ordinary triangles leave (t,c)=(1,4). The two arrows below
   land at precisely the same exceptional cell and both frequencies
   agree there. No extra assumption on that remaining component. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone tone_unit)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem exceptional_zero {x : Modes} (h : x ∈ allClocks true)
    (p : F) (hp : p ≠ 0) : x (run 1 4 0) (p,p*4) = 0 := by
  have all := (every_edges true x).mp h
  have two : p*2 ≠ 0 := mul_ne_zero hp (by decide)
  have three : p*3 ≠ 0 := mul_ne_zero hp (by decide)
  have four : p*4 ≠ 0 := mul_ne_zero hp (by decide)
  have line : x (run 4 2 0) (p,p*2) = 0 := by
    by_contra bad
    have e := (surviving h 4 2 p hp (by decide) bad).1
    exact (by decide : (4:F) ≠ 1) e
  have gone : x (3,2) (p,p*2) = 0 := by
    have step : p*2*(0-2)=p := by
      rw [mul_assoc,show (2:F)*(0-2)=1 by decide,mul_one]
    have e := run_edge (all (p*2) two) 4 2 2 0 p (by decide) (by decide) step
    rw [line,mul_zero,show run 4 2 2=(3,2) by decide] at e
    exact e
  have meeting : ∀ d : F,
      outFreq (d*3) (3,2) (2,4)=(d,d*2) ∧
      inFreq (d*3) (3,2) (2,4)=(d,d*4) ∧
      outFreq (d*4) (1,0) (2,4)=(d,d*4) ∧
      inFreq (d*4) (1,0) (2,4)=(d,d*4) := by decide
  obtain ⟨out₁,in₁,out₂,in₂⟩ := meeting p
  have nt (d : F) : tone d ≠ 0 := by
    intro bad
    have one := tone_unit d
    rw [bad,zero_mul] at one
    exact zero_ne_one one
  have from₁ := all (p*3) three (3,2) (2,4)
  rw [out₁,in₁,gone] at from₁
  have tip : x (2,4) (p,p*4) = 0 := (mul_eq_zero.mp from₁.symm).resolve_left (nt _)
  have from₂ := all (p*4) four (1,0) (2,4)
  rw [out₂,in₂,tip,mul_zero] at from₂
  rw [show run 1 4 0=(1,0) by decide]
  exact from₂

theorem start_zero {x : Modes} (h : x ∈ allClocks true)
    (t c p : F) (hp : p ≠ 0) (hc : c ≠ 0) :
    x (run t c 0) (p,p*c) = 0 := by
  by_contra hn
  obtain ⟨rfl,rfl⟩ := surviving h t c p hp hc hn
  exact hn (exceptional_zero h p hp)

theorem ordinary_zero {x : Modes} (h : x ∈ allClocks true)
    (s k p r : F) (hk : k ≠ 4) (hp : p ≠ 0) (hr : r ≠ 0) :
    x (s,k) (p,r) = 0 := by
  let c := r/p
  let t := s-k*c
  have hc : c ≠ 0 := div_ne_zero hr hp
  have key : run t c k = (s,k) := by simp [run,t]
  have cell : p*c = r := (mul_comm _ _).trans (div_mul_cancel₀ _ hp)
  rw [← key,← cell]
  by_cases e : k=0
  · rw [e]
    exact start_zero h t c p hp hc
  · have nz : 0-k ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
    let u := p/(0-k)
    have hu : u ≠ 0 := div_ne_zero hp nz
    have leg := run_edge ((every_edges true x).mp h u hu)
      t c k 0 p hk (by decide) (div_mul_cancel₀ _ nz)
    rw [leg,start_zero h t c p hp hc,mul_zero]

theorem mixed_zero {x : Modes} (h : x ∈ allClocks true) : mixedRead x = 0 := by
  funext s k p r
  change x (s,k) (p.val,r.val) = 0
  by_cases e : k=4
  · subst k
    let t := port 4 (port 4 s + r.val)
    let l := 4 + p.val
    have hl : l ≠ 4 := by
      intro hl4
      have hp0 : p.val = 0 := add_left_cancel (show (4:F)+p.val = 4+0 by
        rw [add_zero]; exact hl4)
      exact p.property hp0
    have gap : port 4 t - port 4 s = r.val := by
      unfold t
      rw [port_involution]
      ring
    have hs : t ≠ s := by
      intro same
      rw [same,sub_self] at gap
      exact r.property gap.symm
    have leg := (every_edges true x).mp h 1 one_ne_zero (s,4) (t,l)
    have step : l-4=p.val := by unfold l; ring
    simp only [outFreq,inFreq,one_mul,step,gap] at leg
    rw [leg,ordinary_zero h t l p.val _ hl p.property
      (sub_ne_zero.mpr (port_ne l hs)),mul_zero]
  · exact ordinary_zero h s k p.val r.val e p.property r.property

end LegendrePairs.Order25.FifthCensus.GapPair
end
