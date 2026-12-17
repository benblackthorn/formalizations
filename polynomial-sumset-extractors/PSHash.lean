module

public import PSBlocks

/-! Linear hashing by counting pairs of words with equal images. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {b h : ℕ}

private def maskForms (A : Finset (Fin b)) (f : Fin h → V b) : Fin h → V b :=
  fun i p => if p ∈ A then f i p else 0

private theorem masked_value (A : Finset (Fin b)) (f : Fin h → V b) (x : V b) (i : Fin h) :
    blockValues (maskForms A f) x i = ∑ p ∈ A, f i p * x p := by
  simp [blockValues, maskForms, ite_mul]

private theorem add_column {A : Finset (Fin b)} {p : Fin b} (hp : p ∈ A)
    (f : Fin h → V b) (z : V h) (x : V b) (i : Fin h) :
    blockValues (maskForms A (f + fun j q => if q = p then z j else 0)) x i =
      blockValues (maskForms A f) x i + z i * x p := by
  rw [masked_value, masked_value]
  simp [add_mul, Finset.sum_add_distrib, ite_mul, hp]

/-- A difference in one supported coordinate gives equally many matrices for each
output difference. Adding `z` to that column takes the zero fiber to the fiber over `z`. -/
private theorem collision_matrices (h : ℕ) {A : Finset (Fin b)} {x y : V b}
    {p : Fin b} (hp : p ∈ A) (hne : x p ≠ y p) :
    (Finset.univ.filter fun f : Fin h → V b =>
      blockValues (maskForms A f) x = blockValues (maskForms A f) y).card * 2 ^ h =
        Fintype.card (Fin h → V b) := by
  let diff (f : Fin h → V b) :=
    blockValues (maskForms A f) x - blockValues (maskForms A f) y
  let column (z : V h) : Fin h → V b := fun i q => if q = p then z i else 0
  have hbit : x p - y p = 1 := (show ∀ u v : F, u ≠ v → u - v = 1 by decide) _ _ hne
  have shift (f : Fin h → V b) (z : V h) : diff (f + column z) = diff f + z := by
    funext i
    simp only [diff, column, Pi.sub_apply, Pi.add_apply, add_column hp]
    rw [add_sub_add_comm, ← mul_sub, hbit, mul_one]
  have equal (z : V h) :
      (Finset.univ.filter fun f => diff f = z).card =
        (Finset.univ.filter fun f => diff f = 0).card := by
    symm
    apply Finset.card_equiv (Equiv.addRight (column z))
    intro f
    simp [shift]
  have total := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ diff
  simp only [equal, Finset.sum_const, Finset.card_univ, smul_eq_mul] at total
  simpa [V, F, Fintype.card_fun, ZMod.card, diff, sub_eq_zero, mul_comm] using total

variable {α ι : Type} [Fintype ι]

private theorem collisions_at (S : Finset α) (g : ι → α → V h) (y : α)
    (P : α → Prop) [DecidablePred P] {R : ℕ} (hP : (S.filter P).card * R ≤ S.card)
    (hdiff : ∀ x, ¬ P x →
      (Finset.univ.filter fun f => g f x = g f y).card * 2 ^ h = Fintype.card ι) :
    (∑ f, (S.filter fun x => g f x = g f y).card * R * 2 ^ h) ≤
      Fintype.card ι * S.card * (R + 2 ^ h) := by
  let m := Fintype.card ι
  have total :
      (∑ f, (S.filter fun x => g f x = g f y).card) * 2 ^ h ≤
        S.card * m + (S.filter P).card * (m * 2 ^ h) := by
    calc
      _ = ∑ x ∈ S, (Finset.univ.filter fun f => g f x = g f y).card * 2 ^ h := by
        rw [← Finset.sum_mul]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ x ∈ S, (m + if P x then m * 2 ^ h else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : P x
        · rw [ite_eq_left hx]
          apply le_add_left
          apply Nat.mul_le_mul_right
          exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
        · rw [hdiff x hx, ite_eq_right hx, add_zero]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_right_comm]
  calc
    _ ≤ (S.card * m + (S.filter P).card * (m * 2 ^ h)) * R :=
      Nat.mul_le_mul_right R total
    _ = m * S.card * R + (S.filter P).card * R * (m * 2 ^ h) := by rw [add_mul]; ac_rfl
    _ ≤ m * S.card * R + S.card * (m * 2 ^ h) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hP) _
    _ = _ := by rw [mul_add]; unfold m; ac_rfl

private theorem fiber_square_le (S : Finset α) (g : α → V h) (z : V h) :
    (S.filter fun x => g x = z).card ^ 2 ≤
      ∑ y ∈ S, (S.filter fun x => g x = g y).card := by
  let U := S.filter fun x => g x = z
  calc
    _ = ∑ y ∈ U, (S.filter fun x => g x = g y).card := by
      rw [Finset.sum_const_nat (m := U.card), sq]
      intro y hy
      rw [(Finset.mem_filter.mp hy).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A list of linear forms supported on the prescribed coordinates controls all
fiber sizes at once through the average number of colliding pairs. -/
theorem linear_hash : LinearHash := by
  intro a b h R S v A _ hfreq
  let g (f : Fin h → V b) (x : V a) := blockValues (maskForms A f) (v x)
  let score (f : Fin h → V b) :=
    (∑ y ∈ S, (S.filter fun x => g f x = g f y).card) * R * 2 ^ h
  have avg : (∑ f, score f) ≤ ∑ _f : Fin h → V b, S.card ^ 2 * (R + 2 ^ h) := by
    simp only [score, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _y ∈ S, Fintype.card (Fin h → V b) * S.card * (R + 2 ^ h) := by
        apply Finset.sum_le_sum
        intro y _
        apply collisions_at S g y (fun x => ∀ p ∈ A, v x p = v y p) (hfreq (v y))
        intro x hx
        obtain ⟨p, hp⟩ := not_forall.mp hx
        obtain ⟨hmem, hne⟩ := not_imp.mp hp
        exact collision_matrices h hmem hne
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
        ac_rfl
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  refine ⟨maskForms A f, ?_, ?_⟩
  · intro i p hp
    simp [maskForms, hp]
  · intro z
    exact le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right R (fiber_square_le S (g f) z))) hf

end PolynomialSums
