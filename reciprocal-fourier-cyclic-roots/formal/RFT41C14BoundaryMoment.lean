module

public import RFT41C14BoundaryFold

public section

/- Lift keeps the *same* integer coefficients. Products of characters
   are first replaced by the character of the sum of their exponents. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Common integer coefficients for two opposite character readings and a modular moment. -/
structure Lift (q : ℂ) (k : ℕ) (u v : ℂ) (r : K) : Prop where
  present : ∃ a : K → ℤ,
    u = ∑ t, (a t:ℂ)*ψ q t ∧ v = ∑ t, (a t:ℂ)*ψ q (-t) ∧ r = ∑ t : K, (a t:K)*t^k

variable {k : ℕ} {u v u' v' : ℂ} {r s : K}

theorem Lift.digit (h : Lift q k u u' r) (hq : IsPrimitiveRoot q 14)
    (lo : 1 ≤ k) (hi : k ≤ 5) (zero : u = 0) : r = 0 := by
  obtain ⟨a,first,_,second⟩ := h.present
  have flat := equal_fold hq a (first.symm.trans zero)
  rw [second]
  calc
    _ = ∑ t : K, (a 0:K)*t^k :=
      Finset.sum_congr rfl fun t _ => by rw [flat t]
    _ = 0 := by rw [← Finset.mul_sum,power_sum lo hi,mul_zero]

theorem Lift.mirror (h : Lift q k u u' r) (hq : IsPrimitiveRoot q 14)
    (zero : u = 0) : u' = 0 := by
  obtain ⟨a,first,other,_⟩ := h.present
  have flat := equal_fold hq a (first.symm.trans zero)
  have z := wave_sum hq (-1)
  rw [ite_eq_right (by decide : (-1:K) ≠ 0)] at z
  rw [other]
  calc
    _ = ∑ t : K, (a 0:ℂ)*ψ q ((-1)*t) :=
      Finset.sum_congr rfl fun t _ => by rw [flat t,neg_one_mul]
    _ = 0 := by rw [← Finset.mul_sum,z,mul_zero]

theorem Lift.atom (q : ℂ) (k : ℕ) (u : K) : Lift q k (ψ q u) (ψ q (-u)) (u^k) := by
  let a := fun t : K => if t = u then (1:ℤ) else 0
  refine ⟨⟨a,?_,?_,?_⟩⟩
  · rw [Finset.sum_eq_single_of_mem (f:=fun t:K => (a t:ℂ)*ψ q t) u (Finset.mem_univ _)
      (fun t _ l => by simp [a,l])]
    simp [a]
  · rw [Finset.sum_eq_single_of_mem (f:=fun t:K => (a t:ℂ)*ψ q (-t)) u (Finset.mem_univ _)
      (fun t _ l => by simp [a,l])]
    simp [a]

  · rw [Finset.sum_eq_single_of_mem (f:=fun t:K => (a t:K)*t^k) u (Finset.mem_univ _)
      (fun t _ l => by simp [a,l])]
    simp [a]

theorem Lift.sub (A : Lift q k u u' r) (B : Lift q k v v' s) : Lift q k (u-v) (u'-v') (r-s) := by
  obtain ⟨a,au,au',ar⟩ := A.present
  obtain ⟨b,bv,bv',bs⟩ := B.present
  exact ⟨⟨fun t => a t-b t,
    by simp [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,au,bv],
    by simp [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,au',bv'],
    by simp [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,ar,bs]⟩⟩

theorem Lift.scale (A : Lift q k u u' r) (c : ℤ) :
    Lift q k ((c:ℂ)*u) ((c:ℂ)*u') ((c:K)*r) := by
  obtain ⟨a,au,au',ar⟩ := A.present
  exact ⟨⟨fun t => c*a t,
    by simp [Int.cast_mul,mul_assoc,Finset.mul_sum,au],
    by simp [Int.cast_mul,mul_assoc,Finset.mul_sum,au'],
    by simp [Int.cast_mul,mul_assoc,Finset.mul_sum,ar]⟩⟩

theorem Lift.sum (a c : K → ℂ) (b : K → K) (h : ∀ i, Lift q k (a i) (c i) (b i)) :
    Lift q k (∑ i,a i) (∑ i,c i) (∑ i,b i) := by
  have z : Lift q k 0 0 0 := ⟨⟨fun _ => 0,by simp,by simp,by simp⟩⟩
  have aux (S : Layer) : Lift q k (∑ i ∈ S,a i) (∑ i ∈ S,c i) (∑ i ∈ S,b i) := by
    induction S using Finset.induction_on with
    | empty => simpa using z
    | @insert t S ht ih =>
      rw [Finset.sum_insert ht,Finset.sum_insert ht,Finset.sum_insert ht]
      simpa using (h t).sub (z.sub ih)
  exact aux Finset.univ

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
