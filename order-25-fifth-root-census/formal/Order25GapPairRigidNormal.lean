module

public import Order25GapPairRigidOrbit

public section

/- Each invariant is attained via actual independent primary scales and the
   already constructed secondary moves. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem unitize {t : F} (nt : t ≠ 0) (b : F) :
    ∃ x : F, x ≠ 0 ∧ t^2*x*b = bit b := by
  by_cases h : b=0
  · subst b; exact ⟨1,one_ne_zero,by simp [bit]⟩
  have n := mul_ne_zero (pow_ne_zero 2 nt) h
  refine ⟨(t^2*b)⁻¹,inv_ne_zero n,?_⟩
  calc
    _ = (t^2*b)*(t^2*b)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ n,bit,ite_eq_right h]

theorem realize_canon (z : Params) : Compare (shifted z) (shifted (canon z)) := by
  apply (compare_scale z (canon z)).mpr
  rcases z with ⟨a,b,c⟩
  let t := chooseRoot a
  have nt : t ≠ 0 := live_root a
  by_cases h : b=0
  · subst b
    obtain ⟨α,na,u⟩ := unitize nt c
    refine ⟨α,α⁻¹*t,na,mul_ne_zero (inv_ne_zero na) nt,?_⟩
    have e : α*(α⁻¹*t) = t := by rw [← mul_assoc,mul_inv_cancel₀ na,one_mul]
    rw [scaled,e,u,mul_zero]
    simp only [canon,ite_true,residue,t]
  by_cases k : c=0
  · subst c
    obtain ⟨β,nb,u⟩ := unitize nt b
    refine ⟨t*β⁻¹,β,mul_ne_zero nt (inv_ne_zero nb),nb,?_⟩
    have e : t*β⁻¹*β = t := by rw [mul_assoc,inv_mul_cancel₀ nb,mul_one]
    rw [scaled,e,u,mul_zero]
    simp only [canon,ite_eq_right h,ite_true,residue,t,bit]
  refine ⟨b^2*c,b*c^2,mul_ne_zero (pow_ne_zero _ h) k,
    mul_ne_zero h (pow_ne_zero _ k),?_⟩
  have e : (b*c)^4=1 := Strips.fourth (mul_ne_zero h k)
  have j : (b*c)^8=1 := by rw [show (8:ℕ)=4*2 from rfl,pow_mul,e,one_pow]
  simp only [canon,ite_eq_right h,ite_eq_right k,scale]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change a*(b*c)^2 = (b^2*c)^2*(b*c^2)^2*a
    calc
      _ = (b*c)^4*(a*(b*c)^2) := by rw [e,one_mul]
      _ = _ := by ring
  · change 1 = (b^2*c)^2*(b*c^2)^3*b
    exact j.symm.trans (by ring)
  · change 1 = (b^2*c)^3*(b*c^2)^2*c
    exact j.symm.trans (by ring)

theorem compare_canon (z w : Params) :
    Compare (shifted z) (shifted w) ↔ canon z = canon w := by
  refine ⟨ordinary_invariant,fun e => ?_⟩
  have h := realize_canon z
  rw [e] at h
  exact compare_join h (compare_reverse (realize_canon w))

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
