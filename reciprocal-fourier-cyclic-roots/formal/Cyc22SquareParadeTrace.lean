module

public import Cyc22SquareParadeTwin

public section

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

/-- d is supported only at unobserved *keys*. It is not a free
parameter at a key seen with both bits. -/
@[expose] noncomputable def mix (N H : Finset Key) (s d : Key → ℂ) (t : Key) :=
  (if t∈H then d t else 0)+(if t∈N then 2*s t else 0)-s t

/-- Shared-key vanishing and the character equations for the missing coordinates. -/
@[expose] def panelTest (q : ℂ) (Z M N : Finset Key) (a b : Key)
    (α β : ℂ) (d : Key → ℂ) : Prop :=
  (∀ t∈M∩N,shortWave q a b α β t=0) ∧
  ∀ z∈Z, (∑ t∈(M∪N)ᶜ,d t*W q (-z*t)) +
    α*tailEntry q N (z-a)+β*tailEntry q N (z-b)=0

theorem mix_formula {q α β : ℂ} {X M N : Finset Key} {a b : Key}
    {u : Key → ℂ} (law : lines q X M N a b u α β) :
    packet q X u=mix N (M∪N)ᶜ (shortWave q a b α β)
      (fun t => packet q X u t+shortWave q a b α β t) := by
  funext t
  by_cases n : t∈N
  · have v : t∈M∪N := Finset.mem_union.mpr (.inr n)
    rw [mix,ite_eq_right (fun h => Finset.mem_compl.mp h v : t∉(M∪N)ᶜ),ite_eq_left n,law.2 t n]
    ring
  by_cases m : t∈M
  · have v : t∈M∪N := Finset.mem_union.mpr (.inl m)
    rw [mix,ite_eq_right (fun h => Finset.mem_compl.mp h v : t∉(M∪N)ᶜ),ite_eq_right n,law.1 t m]
    ring
  rw [mix,ite_eq_left (by simp [n,m] : t∈(M∪N)ᶜ),ite_eq_right n]
  ring

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
