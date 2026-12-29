module

public import Cyc22TinyFrequency

public section

noncomputable section
namespace Cyc22Tiny11.Orbit

open scoped BigOperators Classical

variable {K : Type} [Field K] (P : Place K)
variable {V A : Layers} {Y : Index → K}

theorem at_row (m : F) (hm : m ≠ 0) (V : Layers) (Y : Index → K)
    (b : Bool) (a : F) :
    (∑ h : F, entry P.z m h * (∑ t : F, shifted V Y b a t h)) =
      adjusted (mode P m hm).z V (frequency P m Y) b a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold adjusted
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have u := one_slot P m hm Y false a t
  have v := one_slot P m hm Y true a t
  by_cases hv : V false t <;> cases b <;>
    simp [shifted,hv,mul_add,Finset.sum_add_distrib,u,v]

theorem all_zero (lower : Picks (twins V) (twins A))
    (upper : Picks (missing A) (missing V)) (data : Packet V A Y) (m : F) :
    frequency P m Y = 0 := by
  by_cases hm : m = 0
  · subst m
    funext b t
    change transform P.z (fun h => Y (b,t,h)) 0 = 0
    simp only [transform,entry,zero_mul,P.zero,one_mul,data.mean_zero]
  refine (mode P m hm).adjusted_kernel V A lower upper (frequency P m Y) ?_ ?_
  · intro b t ht
    simp [frequency,transform,data.off b t ht]
  · intro b a ha
    rw [← at_row P m hm V Y b a]
    simp [data.rows b a ha]

theorem impossible (P : Place K) (lower : Picks (twins V) (twins A))
    (upper : Picks (missing A) (missing V)) (data : Packet V A Y) : False := by
  apply data.live
  funext i
  rcases i with ⟨b,t,h⟩
  have zero : transform P.z (fun s => Y (b,t,s)) = 0 := by
    funext m
    exact congrFun (congrFun (all_zero P lower upper data m) b) t
  have eq := P.inverse (fun s => Y (b,t,s)) h
  rw [zero,transform_zero] at eq
  exact eq.symm

/-- Complex or other characteristic-zero source; only integer relations are carried.
    The binary place is independent of the source embedding. -/
theorem inject (P : Place K) {L : Type} [Field L]
    (e : ℤ →+* L) (inj : Function.Injective e) (r : ℤ →+* K)
    (w : L) (period : w^11 = 1) (live : w ≠ 1)
    (V A : Layers) (lower : Picks (twins V) (twins A))
    (upper : Picks (missing A) (missing V)) (x : Bool → F → L)
    (off : ∀ b t, ¬ V b t → x b t = 0)
    (rows : ∀ b a, A b a → (∑ t : F, piece w x b a t) = 0) : x = 0 := by
  by_contra nx
  obtain ⟨Y,data⟩ := packet e inj r P.two w period live V A x nx off rows
  exact impossible P lower upper data

end Cyc22Tiny11.Orbit
end
