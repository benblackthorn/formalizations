module

public import ADBlocks

/-! Returning all four blocks, then recording only the first two. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {k a : ℕ}

/-- A tuple of complete blocks, split after twice the number of repetitions. -/
abbrev BlockTuple (G : Type) (k a : ℕ) :=
  Fin (2*a*k + (a*k + a*k)) → G

/-- Read arbitrary parts of the first tuple and either or both of the two sums. -/
theorem block_ent (p : Fin k → Law G) (a : ℕ) (r : Fin (2*a*k) → Prop)
    (b c : Prop) :
    ent (blockReturn p a) (fun x =>
      (∑ i, if r i then headPart x i else 0) +
        ((if b then blockY₁ x else 0) + (if c then blockY₂ x else 0))) ≤
      repeatedCollision p (4*a) := by
  let U := Fin.append r (Fin.append (fun _ : Fin (a*k) => b) (fun _ : Fin (a*k) => c))
  have ht := recordEntropy_blockSum_le (fun i => differenceLaw (blockLaws p a i))
    (returnMass_difference_pos _) U
  have he (x : BlockTuple G k a) : blockSum U x =
      (∑ i, if r i then headPart x i else 0) +
        ((if b then blockY₁ x else 0) + (if c then blockY₂ x else 0)) := by
    unfold blockSum
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [U, Fin.append_left, Fin.append_right]
    by_cases hb : b <;> by_cases hc : c <;>
      simp [hb, hc, blockY₁, blockY₂, headPart, tailPart]
  simp only [returnMass_blockLaws, he] at ht
  exact ht

theorem block_subsets (p : Fin k → Law G) (a : ℕ) (r : Fin (2*a*k) → ℕ)
    (hr : ∀ i, r i ≤ 1) :
    ent (blockReturn p a) (fun x => (∑ i, r i • headPart x i) + blockY₁ x) ≤
      repeatedCollision p (4*a) := by
  have h (i : Fin (2*a*k)) (z : G) : r i • z =
      @ite G (r i = 1) (Classical.propDecidable _) z 0 := by
    have := hr i
    rcases show r i = 0 ∨ r i = 1 by omega with h|h <;> simp [h]
  simpa only [h, ite_true, ite_false, add_zero] using block_ent p a (fun i => r i = 1) True False

/-- Once a record gives the subgroup and cosets for the head, apply the partial record
bound to exactly those positions, counting each original list entry twice per pair. -/
theorem block_record (p : Fin k → Law G) (a : ℕ)
    (B : BlockTuple G k a → AddSubgroup G) (S : BlockTuple G k a → G) :
    2 * (a : ℝ) * (∑ x, (blockReturn p a).mass x * ∑ i, collision (p i) (B x)) ≤
      repeatedCollision p (4*a) + recordEntropy (blockReturn p a) (fun x y =>
        S x = S y ∧ B x = B y ∧ ∀ i, headPart x i - headPart y i ∈ B x) := by
  let U : Fin (2*a*k + (a*k + a*k)) → Prop :=
    Fin.append (fun _ => True) (fun _ => False)
  let rel : BlockTuple G k a → BlockTuple G k a → Prop := fun x y =>
    S x = S y ∧ B x = B y ∧ ∀ i, headPart x i - headPart y i ∈ B x
  have hr (x : BlockTuple G k a) : rel x x := ⟨rfl,rfl,fun i => by simp⟩
  have hmem (x y : BlockTuple G k a) (h : rel x y) (i) (hi : U i) : x i - y i ∈ B x := by
    refine Fin.addCases (m := 2*a*k) (n := a*k+a*k)
      (motive := fun j => U j → x j - y j ∈ B x) ?_ ?_ i hi
    · exact fun j _ => h.2.2 j
    · intro j hj
      simp [U] at hj
  have h := collision_le_record_of_subset (blockLaws p a) (returnMass_difference_pos _)
    B U rel hr hmem
  have he (H : AddSubgroup G) :
      (∑ i, if U i then collision (blockLaws p a i) H else 0) =
      2 * (a : ℝ) * ∑ i, collision (p i) H := by
    rw [Fin.sum_univ_add]
    simp only [U, Fin.append_left, Fin.append_right, ite_true, ite_false, Finset.sum_const_zero,
      add_zero, blockLaws_castAdd]
    simpa only [cycleLaws, Nat.cast_mul, Nat.cast_ofNat] using
      sum_cycleLaws p (2*a) (fun u => collision u H)
  simp only [he, returnMass_blockLaws, mul_left_comm _ (2 * (a : ℝ)), ← Finset.mul_sum] at h
  exact h

end ApproximateDuality
