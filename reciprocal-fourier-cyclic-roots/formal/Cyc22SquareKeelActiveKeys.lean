module

public import Cyc22SquareKeelVacancyWave

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem quiet_iff {q : ℂ} (hq : IsPrimitiveRoot q 22) (X : Finset Key) (u : Key → ℂ) :
    (∀ t, Harbor.tune (W q) X u t=0) ↔ (∀ i∈X,u i=0) := by
  constructor
  · intro k i h
    have e := retro_at hq X u i
    simp only [retro,k,zero_mul,Finset.sum_const_zero,ite_eq_left h] at e
    linear_combination (-1/11)*e
  · intro h t
    unfold Harbor.tune
    exact Finset.sum_eq_zero (fun x hx => by rw [h x hx,zero_mul])

theorem active_forward {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X Y M N : Finset Key} {u v : Key → ℂ}
    (h : Harbor.active X Y u v) (k : Harbor.signs (W q) X Y M N u v) :
    Harbor.active (M∪N)ᶜ Y
      (fun t => Harbor.tune (W q) X u t + Harbor.tune (W q) Y v t) v := by
  by_cases s : ∃ y∈Y,v y≠0
  · exact Or.inr s
  left
  have vb := (quiet_iff hq Y v).mpr (fun y hy =>
    by by_contra ne; exact s ⟨y,hy,ne⟩)
  obtain ⟨x,hx,nx⟩ := Or.resolve_right h s
  by_contra a
  apply nx
  refine (quiet_iff hq X u).mp ?_ x hx
  intro t
  by_cases m : t∈M
  · simpa [vb] using k.1 t m
  by_cases n : t∈N
  · simpa [vb] using k.2 t n
  have t0 : t∈(M∪N)ᶜ := by simp [m,n]
  by_contra nz
  exact a ⟨t,t0,by simpa [vb] using nz⟩

theorem active_backward {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X Y M N : Finset Key} {d u v : Key → ℂ}
    (h : Harbor.active (M∪N)ᶜ Y d v)
    (k : Harbor.tune (W q) X u=assign (M∪N)ᶜ N d (Harbor.tune (W q) Y v)) :
    Harbor.active X Y u v := by
  by_cases s : ∃ y∈Y,v y≠0
  · exact Or.inr s
  left
  have vb := (quiet_iff hq Y v).mpr (fun y hy =>
    by by_contra ne; exact s ⟨y,hy,ne⟩)
  obtain ⟨t,ht,nt⟩ := Or.resolve_right h s
  by_contra a
  have z := (quiet_iff hq X u).mpr (fun x hx =>
    by by_contra ne; exact a ⟨x,hx,ne⟩) t
  rw [k] at z
  have n : t∉N := fun hn => (Finset.mem_compl.mp ht) (Finset.mem_union.mpr (.inr hn))
  have m : t∉M := fun hm => (Finset.mem_compl.mp ht) (Finset.mem_union.mpr (.inl hm))
  exact nt (by simpa [assign,retain,Cyc22.Rect.pad,m,n,vb] using z)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
