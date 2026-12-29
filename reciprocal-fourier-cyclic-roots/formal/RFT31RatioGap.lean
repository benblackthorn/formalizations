module

public import RFT31RatioStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}

open T39Six

theorem byStart (I : Finset R) (z : R → ℂ) (h : R) :
    readGap I z h = ∑ i ∈ I.filter (fun i => i+h ∈ I), 4*(z (i+h)/z i) := by
  symm
  unfold readGap
  refine Finset.sum_bij (fun i _ => (i+h,i)) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hi⟩,?_⟩
    change i+h-i = h
    rw [add_comm,add_sub_cancel_right]
  · intro i _ j _ he
    exact congrArg Prod.snd he
  · rintro ⟨a,b⟩ hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    have hab : a = b + h := by
      have e : a-b = h := he
      rw [sub_eq_iff_eq_add] at e
      exact e.trans (add_comm _ _)
    subst a
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,ha⟩,rfl⟩
  · intro i _
    rfl

theorem gapForm (I : Finset R) (z : R → ℂ) (h : R) :
    readGap I z h =
      ∑ i : R, if i ∈ I ∧ i+h ∈ I then 4*(z (i+h)/z i) else 0 := by
  have he : I.filter (fun i => i+h ∈ I) =
      Finset.univ.filter (fun i => i ∈ I ∧ i+h ∈ I) := by
    ext i
    simp
  rw [byStart,he,Finset.sum_filter]

theorem zeroGap (I : Finset R) (z : R → ℂ) (hz : ∀ i ∈ I, z i ≠ 0) :
    readGap I z 0 = (I.card : ℂ) * 4 := by
  rw [byStart]
  have he : I.filter (fun i => i+0 ∈ I) = I := by ext i; simp
  rw [he]
  calc
    _ = ∑ _i ∈ I, (4 : ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [add_zero,div_self (hz i hi),mul_one]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
