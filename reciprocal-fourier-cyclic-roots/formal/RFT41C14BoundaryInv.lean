module

public import RFT41C14BoundaryChar

public section

/- Fourier inversion on the actual key set. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem inverse (hq : IsPrimitiveRoot q 14) (x : Slice) (p : K) :
    (∑ t : K, ψ q ((-p)*t) * image q x t) = 7*x p := by
  simp only [image_eq hq,Finset.mul_sum]
  rw [Finset.sum_comm]
  have one (i : K) :
      (∑ t : K, ψ q ((-p)*t) * (ψ q (i*t) * x i)) =
        (if -p+i = 0 then 7 else 0) * x i := by
    rw [← wave_sum hq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [add_mul,ψ_add hq,mul_assoc]
  simp only [one]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) ?_]
  · rw [neg_add_cancel,ite_eq_left rfl]
  · intro i _ ne
    have bad : -p+i ≠ 0 := fun z => ne (by
      calc
        i = p + (-p+i) := by ring
        _ = p := by rw [z,add_zero])
    rw [ite_eq_right bad,zero_mul]

theorem ψ_pow (hq : IsPrimitiveRoot q 14) (x : K) (n : ℕ) :
    ψ q x ^ n = ψ q (x*(n:K)) := by
  induction n with
  | zero => simp [ψ_zero]
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,ψ_add hq]

/-- Sign equal to minus one precisely on the chosen residue subset. -/
@[expose] def stripe (Z : Layer) (t : K) : ℤ := if t ∈ Z then -1 else 1

theorem stripe_sum {R : Type} [CommRing R] (Z : Layer) (f : K → R) :
    (∑ t, (stripe Z t:R) * f t) = (∑ t, f t) - 2 * ∑ t ∈ Z, f t := by
  have e : Finset.univ.filter (fun t => t ∈ Z) = Z := by ext; simp
  have k : (∑ t : K, if t ∈ Z then f t else 0) = ∑ t ∈ Z, f t := by
    rw [← Finset.sum_filter,e]
  rw [← k,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases m : t ∈ Z <;> simp [stripe,m]; ring

theorem all_keys (V : Mask) (size : V.card = 7) (zero : (Both V).card = 0) (t : K) :
    t ∈ layer V false ∨ t ∈ layer V true := by
  have f := keys_count V
  have e : ((keys V)ᶜ).card = 0 := by rw [Finset.card_compl,ZMod.card]; omega
  by_contra n
  have bad : t ∈ (keys V)ᶜ := Finset.mem_compl.mpr fun m => n (Finset.mem_union.mp m)
  have hi := Finset.card_pos.mpr (show ((keys V)ᶜ).Nonempty from ⟨t,bad⟩)
  omega

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
