module

public import RFT31ParityModes

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

theorem switchedBlock (ha : chart A) (hm : zeros (read A x) = cut b (!b)) :
    read A (block x b) (anchor b) ≠ 0 ∧
    ∀ k, k ≠ anchor b → read A (block x b) k = 0 := by
  constructor
  · rw [readBlock ha,ite_eq_left (anchorParity b)]
    apply mul_ne_zero (by norm_num)
    intro h
    have he := (mem_zeros (read A x) (anchor b)).mpr h
    rw [hm,trap b _ (anchorParity b)] at he
    exact he rfl
  · intro k hk
    rw [readBlock ha]
    by_cases h : parity k = b
    · have he : k ∈ zeros (read A x) := by rw [hm,trap b k h]; exact hk
      rw [ite_eq_left h,(mem_zeros _ _).mp he,mul_zero]
    · rw [ite_eq_right h]

/-- One surviving coefficient in the dual table forces every coordinate nonzero. -/
theorem singleOccupied (hd : dual A B) (hb : chart B) {k : Time}
    (hk : read A x k ≠ 0) (ht : ∀ i, i ≠ k → read A x i = 0) (j : Time) : x j ≠ 0 := by
  let v : Time → ℂ := fun i => if i = j then 1 else 0
  have hv : read B v k = B k j := by simp [BoundaryFibre.read, v]
  have hs : (∑ i, x i * v i) = x j := by simp [v]
  have he := hd x v
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [ht i hi,zero_mul])
    (fun h => (h (Finset.mem_univ k)).elim),hv,hs] at he
  intro hj
  rw [hj,mul_zero] at he
  exact (mul_ne_zero hk (hb.2 k j)) he

theorem switchSmall (ha : chart A) (hb : chart B) (hd : dual A B)
    (hm : zeros (read A x) = cut b (!b)) : (zeros x).card ≤ 13 := by
  obtain ⟨hk,ht⟩ := switchedBlock ha hm
  have hu := singleOccupied hd hb hk ht
  rw [splitCard]
  calc
    _ ≤ ∑ _i : R, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have hp : base i ∈ zeros x → alt i ∉ zeros x := by
        intro hf hg
        apply hu (base i)
        change x (base i) + sign b * x (alt i) = 0
        rw [(mem_zeros _ _).mp hf,(mem_zeros _ _).mp hg,mul_zero,add_zero]
      by_cases h : base i ∈ zeros x
      · simp [h,hp h]
      · rw [ite_eq_right h,zero_add]
        by_cases he : alt i ∈ zeros x <;> simp [he]
    _ = 13 := by simp [R,ZMod.card]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
