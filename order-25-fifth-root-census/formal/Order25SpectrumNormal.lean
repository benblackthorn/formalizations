module

public import Order25GapPairRigidOrbit

public import Order25SpectrumCubic
public import Order25LabelsSixStatement

public section

/- Exactly the printed row order: 0, 100, 200, 010, 001, 011. The last triple
   has first coefficient zero. The moves act on the original ordered exponents. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
open GapPair.Projected.Rigid renaming bit → coefficient

open SixTables (code member)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem members (n : Fin 6) :
    member n = abc (code n).1 (code n).2.1 (code n).2.2 := by
  funext i j
  simp only [member,abc,General.digit_at,sparse,General.basic,Equiv.refl_apply]
  ring

theorem zero_tail (a : F) : ∃ n : Fin 6, Compare (member n) (abc a 0 0) := by
  have pick : ∀ a : F, ∃ (n : Fin 6) (u : F),
      u ≠ 0 ∧ (code n).2.1=0 ∧ (code n).2.2=0 ∧ u^2*(code n).1=a := by decide
  obtain ⟨n,u,nu,h,k,e⟩ := pick a
  refine ⟨n,?_⟩
  rw [members,h,k]
  simpa only [one_pow,one_mul,mul_one,mul_zero,add_zero,e] using
    scaled (code n).1 0 0 u 1 0 0 nu one_ne_zero

/-- Replace zero by one to obtain a nonzero scale while preserving every nonzero input. -/
def lifted (x : F) : F := if x=0 then 1 else x

theorem tails (b c : F) (nz : b ≠ 0 ∨ c ≠ 0) :
    ∃ n : Fin 6, Compare (member n) (abc 0 b c) := by
  have form : ∀ b c : F, b≠0 ∨ c≠0 →
      ∃ n : Fin 6, code n = (0,coefficient b,coefficient c) := by decide
  obtain ⟨n,val⟩ := form b c nz
  let u := lifted b ^ 3 * lifted c ^ 2
  let v := lifted b ^ 2 * lifted c ^ 3
  have good : u ≠ 0 ∧ v ≠ 0 ∧ u^3*v^2*coefficient b = b ∧ u^2*v^3*coefficient c = c :=
    (show ∀ b c : F,
      let u := lifted b ^ 3 * lifted c ^ 2; let v := lifted b ^ 2 * lifted c ^ 3;
      u ≠ 0 ∧ v ≠ 0 ∧ u^3*v^2*coefficient b=b ∧ u^2*v^3*coefficient c=c
      by decide) b c
  obtain ⟨nu,nv,s,t⟩ := good
  refine ⟨n,?_⟩
  rw [members,val]
  simpa only [mul_zero,add_zero,s,t] using
    scaled 0 (coefficient b) (coefficient c) u v 0 0 nu nv

theorem six (a b c : F) : ∃ n : Fin 6, Compare (member n) (abc a b c) := by
  by_cases h : b ≠ 0 ∨ c ≠ 0
  · obtain ⟨n,e⟩ := tails b c h
    exact ⟨n,compare_join e (shift_first _ _ _ h)⟩
  · have u : b=0 := Classical.byContradiction fun hb => h (Or.inl hb)
    have v : c=0 := Classical.byContradiction fun hc => h (Or.inr hc)
    rw [u,v]
    exact zero_tail a

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
