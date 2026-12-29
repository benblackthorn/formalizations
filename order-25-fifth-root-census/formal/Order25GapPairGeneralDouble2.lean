module

public import Order25GapPairGeneralDetect2
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- One additional reading per nonzero step makes the paired sampling map injective under the
fixed-return condition. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Two sets of unmixed values, one value per step and state and one extra per nonzero step. -/
abbrev Signals :=
  ((Pure → ℂ) × (Pure → ℂ)) × (((NZ × State) → ℂ) × (NZ → ℂ))

theorem signal_size : Module.finrank ℂ Signals = 214 := by
  simp only [Signals,Module.finrank_prod,Module.finrank_pi,pure_size,
    Fintype.card_prod,nz_size,State,F,ZMod.card]

/-- Combine solutions at fibre zero by state code and read the second at chosen states. -/
def doubleAt (P : Rays) (T : PhaseTable) (j : NZ → State) :
    (↥(Rayspace P T) × ↥(Rayspace P T)) →ₗ[ℂ] Signals where
  toFun z := ((pureRead z.1.val,pureRead z.2.val),
    (fun t => siteValue z.1.val t.1 0 t.2 + code t.2 * siteValue z.2.val t.1 0 t.2,
     fun p => siteValue z.2.val p 0 (j p)))
  map_add' a b := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext t
      change (siteValue a.1.val t.1 0 t.2 + siteValue b.1.val t.1 0 t.2) +
        code t.2 * (siteValue a.2.val t.1 0 t.2 + siteValue b.2.val t.1 0 t.2) =
        siteValue a.1.val t.1 0 t.2 + code t.2 * siteValue a.2.val t.1 0 t.2 +
        (siteValue b.1.val t.1 0 t.2 + code t.2 * siteValue b.2.val t.1 0 t.2)
      ring
    · rfl
  map_smul' c a := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext t
      change c * siteValue a.1.val t.1 0 t.2 + code t.2 * (c * siteValue a.2.val t.1 0 t.2) =
        c * (siteValue a.1.val t.1 0 t.2 + code t.2 * siteValue a.2.val t.1 0 t.2)
      ring
    · rfl

theorem inject_double (P : Rays) (T : PhaseTable) (j : NZ → State)
    (one : ∀ p u, Closed P p u → u=j p) : Function.Injective (doubleAt P T j) := by
  have van (z : ↥(Rayspace P T) × ↥(Rayspace P T)) (e : doubleAt P T j z=0) : z=0 := by
    have hx := (paths_iff P T _).mp z.1.property
    have hy := (paths_iff P T _).mp z.2.property
    have mix (p : NZ) (u : State) :
        siteValue z.1.val p 0 u + code u * siteValue z.2.val p 0 u = 0 :=
      congrFun (congrArg (fun t : Signals => t.2.1) e) (p,u)
    have kill (p : NZ) (u : State) : siteValue z.2.val p 0 u = 0 := by
      by_contra nz
      have unique := one p u (fixed_by_code hx hy (mix p) u nz)
      apply nz
      rw [unique]
      exact congrFun (congrArg (fun t : Signals => t.2.2) e) p
    apply Prod.ext
    · apply Subtype.ext
      apply vanishes hx (congrArg (fun t : Signals => t.1.1) e)
      intro p u
      have d := mix p u
      rw [kill,mul_zero,add_zero] at d
      exact d
    · exact Subtype.ext (vanishes hy (congrArg (fun t : Signals => t.1.2) e) kill)
  intro x y e
  apply sub_eq_zero.mp
  apply van
  rw [map_sub,e,sub_self]

theorem two_returns {P : Rays} {T : PhaseTable} (high : 48 ≤ signed phase (letter P T)) :
    ∃ (h : NZ) (s t : Equiv.Perm F), Midpoints P h s ∧ Midpoints P h t ∧ s ≠ t := by
  classical
  by_contra fewer
  have keep (p : NZ) : ∃ j, ∀ u, Closed P p u → u=j := by
    by_cases e : ∃ v, Closed P p v
    · obtain ⟨v,s,hs,vs,rs⟩ := e
      refine ⟨v,?_⟩
      rintro u ⟨t,ht,ut,rt⟩
      have tst : s=t := by
        by_contra d
        exact fewer ⟨p,s,t,hs,ht,d⟩
      subst t
      exact Prod.ext (ut.symm.trans vs) (Subtype.ext (rt.symm.trans rs))
    · exact ⟨(0,⟨1,one_ne_zero⟩),fun u hc => (e ⟨u,hc⟩).elim⟩
  let j := fun p => Classical.choose (keep p)
  have inj := inject_double P T j (fun p => Classical.choose_spec (keep p))
  have low := Strips.linear_bound _ inj
  rw [Module.finrank_prod,signal_size] at low
  have hi := high_real high
  omega

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
