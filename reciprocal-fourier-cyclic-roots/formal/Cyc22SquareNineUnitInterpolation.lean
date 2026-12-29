module

public import Cyc22SquareNineUnitTopMoments

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators Classical

namespace Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem total_unit_weight (d e : Z) (n : ℕ) (hn : n ≤ 3) :
    (∑ t : Z, weightAt d e n t) = 0 := by
  have zero (k : ℕ) (hk : k ≤ 5) : (∑ t : Z, t^k) = 0 := by
    by_cases h : k=0
    · subst k
      decide
    · exact vanish_powers k (Nat.pos_of_ne_zero h) hk
  simp only [weight_expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [zero (n+2) (by omega),zero (n+1) (by omega),zero n (by omega),
    mul_zero,mul_zero,sub_zero,add_zero]

private theorem actual_weight_zero {M N : Finset Z} {d e : Z}
    (holes : (M∪N)ᶜ=({d,e}:Finset Z)) (dis : M∩N=∅)
    (stopzero : ∀ n ≤ 3, stop (signs M N) d e n=0)
    (n : ℕ) (hn : n ≤ 3) : (∑ t ∈ M, weightAt d e n t)=0 := by
  have eq := half (M:=M) (N:=N) (weightAt d e n) (total_unit_weight d e n hn) (by
    intro t hm hN
    have ht : t ∈ (M∪N)ᶜ := Finset.mem_compl.mpr
      (fun m => (Finset.mem_union.mp m).elim hm hN)
    rw [holes,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [weightAt]) (by
    intro t hm hN
    have ht : t ∈ M∩N := Finset.mem_inter.mpr ⟨hm,hN⟩
    rw [dis] at ht
    exact False.elim (Finset.notMem_empty _ ht))
  rw [signed_weight,stopzero n hn] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by decide : (2:Z) ≠ 0)

/-- A four-key minority cannot have all four consecutive weighted moments zero. -/
theorem impossible_four_weights {M N : Finset Z} {d e : Z}
    (m : M.card=4) (holes : (M∪N)ᶜ=({d,e}:Finset Z)) (dis : M∩N=∅)
    (stopzero : ∀ n ≤ 3, stop (signs M N) d e n=0) : False := by
  obtain ⟨a,b,c,f,ab,ac,af,bc,bf,cf,rfl⟩ := Finset.card_eq_four.mp m
  have out (t : Z) (ht : t=d ∨ t=e) : t ∉ ({a,b,c,f}:Finset Z) := by
    have hm : t ∈ (({a,b,c,f}:Finset Z)∪N)ᶜ := by
      rw [holes,Finset.mem_insert,Finset.mem_singleton]
      exact ht
    intro ha
    exact (Finset.mem_compl.mp hm) (Finset.mem_union.mpr (.inl ha))
  have ad : a ≠ d := fun eq => out a (.inl eq) (by simp)
  have ae : a ≠ e := fun eq => out a (.inr eq) (by simp)
  have h0 := actual_weight_zero holes dis stopzero 0 (by decide)
  have h1 := actual_weight_zero holes dis stopzero 1 (by decide)
  have h2 := actual_weight_zero holes dis stopzero 2 (by decide)
  have h3 := actual_weight_zero holes dis stopzero 3 (by decide)
  have lin : (∑ t ∈ ({a,b,c,f}:Finset Z),
      weightAt d e 0 t*((t-b)*(t-c)*(t-f)))=0 := by
    calc
      _ = (∑ t ∈ ({a,b,c,f}:Finset Z),weightAt d e 3 t) -
          (b+c+f)*(∑ t ∈ ({a,b,c,f}:Finset Z),weightAt d e 2 t) +
          (b*c+b*f+c*f)*(∑ t ∈ ({a,b,c,f}:Finset Z),weightAt d e 1 t) -
          (b*c*f)*(∑ t ∈ ({a,b,c,f}:Finset Z),weightAt d e 0 t) := by
        simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        simp only [weightAt,pow_zero,one_mul,pow_one]
        ring
      _ = 0 := by rw [h0,h1,h2,h3]; ring
  rw [Finset.sum_insert (by simp [ab,ac,af]),Finset.sum_insert (by simp [bc,bf]),
    Finset.sum_insert (by simp [cf]),Finset.sum_singleton] at lin
  have bad : (a-d)*(a-e)*(a-b)*(a-c)*(a-f)=0 := by
    simpa only [weightAt,pow_zero,one_mul,sub_self,zero_mul,mul_zero,add_zero,
      mul_assoc] using lin
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr ad) (sub_ne_zero.mpr ae)) (sub_ne_zero.mpr ab))
    (sub_ne_zero.mpr ac)) (sub_ne_zero.mpr af)) bad

end Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue
