module

public import Cyc22SquareParadeLabels

public section

open Cyc22.Shared93 renaming W_add → wave_add

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

/-- The two target-source spikes of the 6+2 problem. -/
@[expose] noncomputable def spike (q : ℂ) (N : Finset Key) (a z : Key) :=
  tailEntry q N (z-a)

theorem original_spike (q : ℂ) (N : Finset Key) (a z : Key) :
    spike q N a z = 2*(∑ t∈N,W q ((a-z)*t)) - if z=a then 11 else 0 := by
  unfold spike tailEntry beam
  rw [show -(z-a)=a-z by ring]
  by_cases e : z=a
  · subst z; simp
  · rw [ite_eq_right (sub_ne_zero.mpr e),ite_eq_right e]

theorem plain_panel {q : ℂ} {X M N : Finset Key}
    (sep : (M∩N).card=0) (a b : Key) (α β : ℂ) (d : Key → ℂ) :
    panelTest q Xᶜ M N a b α β d ↔
      equations q Xᶜ (M∪N)ᶜ (spike q N a) (spike q N b) α β d := by
  constructor
  · exact fun h => h.2
  · intro law
    refine ⟨?_,law⟩
    intro t ht
    rw [Finset.card_eq_zero.mp sep] at ht
    exact (Finset.notMem_empty _ ht).elim

/-- h is the one key seen on both physical bits. At h the short
packet is forced to vanish. Nothing is divided by a Fourier sum. -/
@[expose] noncomputable def ratio (q : ℂ) (a b h : Key) := W q ((a-b)*h)

theorem phase_unit {q : ℂ} (hq : IsPrimitiveRoot q 22) (x : Key) :
    W q x≠0 := by
  have p : W q x * W q (-x)=1 := by
    rw [←wave_add hq,add_neg_cancel,W_zero]
  intro z
  rw [z,zero_mul] at p
  exact zero_ne_one p

theorem short_at {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (a b h : Key) (α β : ℂ) :
    shortWave q a b α β h=(α*ratio q a b h+β)*W q (b*h) := by
  unfold shortWave ratio
  rw [add_mul,mul_assoc,←wave_add hq,show (a-b)*h+b*h=a*h by ring]

theorem common_iff {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (a b h : Key) (α β : ℂ) :
    shortWave q a b α β h=0 ↔ β= -(α*ratio q a b h) := by
  rw [short_at hq]
  constructor
  · intro g
    have e := (mul_eq_zero.mp g).resolve_right (phase_unit hq _)
    linear_combination e
  · intro e
    rw [e,add_neg_cancel,zero_mul]

/-- Combination of two spike columns eliminating a shared position. -/
@[expose] noncomputable def singleSpike (q : ℂ) (N : Finset Key) (a b h z : Key) :=
  spike q N a z-ratio q a b h*spike q N b z

/-- Additional character column for a distinguished hole. -/
@[expose] noncomputable def another (q : ℂ) (w z : Key) := W q (-z*w)

/-- Reduced panel equations with one hole separated and a single spike combination. -/
@[expose] def sharedTest (q : ℂ) (X M N : Finset Key) (a b h w : Key)
    (α γ : ℂ) (d : Key → ℂ) : Prop :=
  equations q Xᶜ (((M∪N)ᶜ).erase w) (singleSpike q N a b h) (another q w) α γ d

theorem vanish_shared {q α β : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b h : Key} {d : Key → ℂ}
    (one : M∩N={h}) (p : panelTest q Xᶜ M N a b α β d) :
    β= -(α*ratio q a b h) :=
  (common_iff hq a b h α β).mp (p.1 h (by rw [one]; simp))

theorem free_read (q : ℂ) {H : Finset Key} {w : Key} (seen : w∈H)
    (a b h : Key) (N : Finset Key) (α : ℂ) (d : Key → ℂ) (z : Key) :
    (∑ t∈H,d t*W q (-z*t))+α*tailEntry q N (z-a) +
      (-(α*ratio q a b h))*tailEntry q N (z-b) =
    (∑ t∈H.erase w,d t*W q (-z*t)) +
      α*singleSpike q N a b h z+d w*another q w z := by
  rw [←Finset.sum_erase_add H (fun t => d t*W q (-z*t)) seen]
  unfold singleSpike spike another
  ring

theorem common_read {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {h w : Key} (one : M∩N={h}) (free : w∈(M∪N)ᶜ)
    (a b : Key) (α : ℂ) (d : Key → ℂ) :
    panelTest q Xᶜ M N a b α (-(α*ratio q a b h)) d ↔
      sharedTest q X M N a b h w α (d w) d := by
  constructor
  · intro p z hz
    exact (free_read q free a b h N α d z).symm.trans (p.2 z hz)
  · intro p
    refine ⟨?_,?_⟩
    · intro t ht
      rw [one,Finset.mem_singleton] at ht
      subst t
      exact (common_iff hq _ _ _ _ _).mpr rfl
    · intro z hz
      exact (free_read q free a b h N α d z).trans (p z hz)

/-- Replacement of the value at a single specified key. -/
@[expose] noncomputable def putAt (w : Key) (γ : ℂ) (d : Key → ℂ) (t : Key) :=
  if t=w then γ else d t

theorem supply_key {q α γ : ℂ} {X M N : Finset Key}
    {a b h w : Key} {d : Key → ℂ} (p : sharedTest q X M N a b h w α γ d) :
    sharedTest q X M N a b h w α (putAt w γ d w) (putAt w γ d) := by
  intro z hz
  have e : (∑ t∈((M∪N)ᶜ).erase w,putAt w γ d t*W q (-z*t)) =
      ∑ t∈((M∪N)ᶜ).erase w,d t*W q (-z*t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [putAt,ite_eq_right (Finset.mem_erase.mp ht).1]
  rw [e,putAt,ite_eq_left rfl]
  exact p z hz

theorem recover_panel {q α γ : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b h w : Key} {d : Key → ℂ}
    (one : M∩N={h}) (free : w∈(M∪N)ᶜ)
    (p : sharedTest q X M N a b h w α γ d) :
    panelTest q Xᶜ M N a b α (-(α*ratio q a b h)) (putAt w γ d) :=
  (common_read (X:=X) hq one free _ _ _ _).mpr (supply_key p)

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
