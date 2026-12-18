module

public import ConductorDescent.Interval.Small.Eleven.Equal

/-!
# Orders allowed by the short cycles and the cubic inequality
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


theorem Wave.alphabet (h : Wave k q A B W) (some : (live W).Nonempty) :
    ∃ D, (D = 9 ∨ D = 15 ∨ D = 21) ∧ AllLetters D (terms W) := by
  obtain ⟨p,r,pp,rp,lo,lo',hi,a,ha,b,hb,e⟩ := h.two some
  have closed := fun z hz => h.stable (z := z) hz
  by_cases eq : p = r
  · subst r
    have allowed : p*3 = 9 ∨ p*3 = 15 ∨ p*3 = 21 := by
      have : p ≤ 5 := by omega
      interval_cases p <;> first | decide | contradiction
    refine ⟨p*3,allowed,?_⟩
    obtain ⟨x,hx,y,hy,hit⟩ := h.hit some
    obtain ⟨uy,uxy⟩ := mem_filter.mp hy
    have mem : W y⁻¹ ∈ terms W := by
      refine occurrence.mpr ⟨y⁻¹,member.mpr ?_,rfl⟩
      rw [h.inverse,star_ne_zero]
      exact member.mp uy
    intro z hz
    apply equal_order h.odd pp e closed h.valid _ hz
    refine ⟨W x,occurrence.mpr ⟨x,hx,rfl⟩,W y⁻¹,mem,
      W (x⁻¹*y),occurrence.mpr ⟨_,uxy,rfl⟩,?_⟩
    rw [h.inverse]
    exact hit
  have allowed : p*r = 9 ∨ p*r = 15 ∨ p*r = 21 := by
    have lp : p ≤ 7 := by omega
    have lr : r ≤ 7 := by omega
    interval_cases p <;> interval_cases r <;> first | decide | contradiction
  exact ⟨p*r,allowed,fun _ hz => mixed_order h.odd pp rp eq ha hb e closed hz⟩

end ConductorDescent.Interval.Small.ElevenSites
