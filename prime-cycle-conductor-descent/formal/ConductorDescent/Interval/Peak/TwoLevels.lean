module

public import ConductorDescent.Interval.Peak.BundleCases
import ConductorDescent.Interval.Peak.Parity
import ConductorDescent.Interval.Peak.Source

/-!
# The two-level theorem from uncoloured transition counts
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z u v w k : ℤ}
  {R S : Slots p (Fin 3) G}

private theorem no_bundle (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (l : Two a) (r : Two b) (dv : Slots.Divisible R S a b)
    (pos : 0 < k) (fan : Bundle a k) (one : ∀ d, d = 3*k ∨ d = -(3*k) → (edges b d).card = 1) :
    False := by
  obtain ⟨d,i,sign,pair⟩ := fan
  obtain ⟨j,hj⟩ := card_eq_one.mp (one d sign)
  let U := oddSites (R.lift a)
  let V := oddSites (S.lift b)
  have c : Exit.Census p U V := by
    refine ⟨lo,n,?_,?_,cross_dvd pp (by omega) dv⟩
    · exact (odd_card pp.pos (R.lifting a)).trans (by rw [show (oddSites a).card = 2 from l])
    · exact (odd_card pp.pos (S.lifting b)).trans (by rw [show (oddSites b).card = 2 from r])
  have size := R.card_sites pp.pos i
  have cap (m : Idx) : (S.sites m).card ≤ p := by
    have := S.card_sites pp.pos m
    split_ifs at this <;> omega
  have bound := Nat.mul_le_mul (cap j.1) (cap j.2)
  have tget (x : G) : x ∈ U ↔ Odd ((R.slot x).elim 0 a) :=
    ⟨fun m => (mem_filter.mp m).2, fun m => mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have terms (t : G) : p ∣ R.terms a d t + cuts (S.sites j.1) (S.sites j.2) t := by
    have h := dv d (by omega) t
    rwa [total S,hj,sum_singleton] at h
  rcases pair with odd|⟨ne,even⟩
  · apply c.odd_target (B := R.sites i) (pp.odd_of_ne_two (by omega))
      (by split_ifs at size <;> omega) bound
    intro t
    have eq : R.terms a d t = cuts (R.sites i) U t := by
      apply congrArg Finset.card
      ext x
      simp only [mem_filter,mem_univ,true_and,odd,R.mem_sites,tget]
    rw [← eq]
    exact terms t
  apply c.even_target (pp.odd_of_ne_two (by omega)) (by simpa [ne] using size :
    (R.sites i).card = p) bound
  intro t
  have eq : R.terms a d t = cuts (R.sites i) Uᶜ t := by
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,even,R.mem_sites,mem_compl,tget]
  rw [← eq]
  exact terms t

/-- Given two odd blocks in each partition, suppose p divides the pooled count
at every lag and every nonzero height difference. Each side takes just two heights. -/
theorem two_levels (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (l : Two a) (r : Two b) (dv : Slots.Divisible R S a b) : Flat a ∧ Flat b := by
  obtain ⟨x,y,z,f⟩ := normal l
  obtain ⟨u,v,w,g⟩ := normal r
  have ⟨evs,ods⟩ := rich pp lo n l r dv f g
  rcases even_four evs f g with ans|⟨d,t|t⟩
  · exact ans
  · obtain ⟨k,pos,fan,one⟩ := arrangement f g t ods
    exact False.elim (no_bundle pp lo n r l dv.swap pos fan one)
  obtain ⟨k,pos,fan,one⟩ := arrangement g f t ods.flip
  exact False.elim (no_bundle pp lo n l r dv pos fan one)

end Balanced

end ConductorDescent.Interval.Peak
