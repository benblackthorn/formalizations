module

public import PolynomialSums

/-! Finite fibers, union bounds and translation of events with binary error exponents. -/

public section
open Classical
namespace PolynomialSums

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {b : ℕ}

theorem cube_size (n : ℕ) : (Finset.univ : Finset (V n)).card = 2 ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- If the average fiber size is at least `l`, one fiber has at least `l` points. -/
theorem exists_large_fiber {l : ℕ} {ι β : Type} [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → β) (hb : 0 < Fintype.card β)
    (hsize : Fintype.card β * l ≤ s.card) :
    ∃ b : β, l ≤ (s.filter fun i => f i = b).card := by
  let _ := Fintype.card_pos_iff.mp hb
  have hsum : ∑ _ : β, l ≤ ∑ b, (s.filter fun i => f i = b).card := by
    simpa [Finset.sum_card_fiberwise_eq_card_filter] using hsize
  obtain ⟨b, _, h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨b, h⟩

private theorem count_fibers (P : ι → α → Prop) (h : ∀ i, Rare (P i) b) :
    Nat.card (Σ i, {x // P i x}) * 2 ^ b ≤ Fintype.card ι * Fintype.card α := by
  rw [Nat.card_sigma, Finset.sum_mul]
  calc
    _ ≤ ∑ _i : ι, Fintype.card α := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Count a cover of an event, allowing overlaps between the pieces. -/
theorem rare_cover {α ι : Type} [Fintype α] [Fintype ι]
    {P : α → Prop} (Q : ι → α → Prop) {k : ℕ}
    (cover : ∀ x, P x → ∃ i, Q i x) (bound : ∀ i, Rare (Q i) k)
    (cost : Fintype.card ι * 2 ^ b ≤ 2 ^ k) : Rare P b := by
  have witness : ∀ x : {x // P x}, ∃ i, Q i x.val := fun x => cover x.val x.property
  let encode (x : {x // P x}) : Σ i, {a // Q i a} :=
    ⟨choose (witness x), x.val, choose_spec (witness x)⟩
  have inj : Function.Injective encode := by
    intro x y e
    exact Subtype.ext (congrArg (fun w : Σ i, {a // Q i a} => w.2.val) e)
  have total : Nat.card {x // P x} * 2 ^ k ≤ Fintype.card ι * Fintype.card α := by
    refine (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective encode inj)).trans ?_
    exact count_fibers Q bound
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ k) ?_ (Nat.pow_pos (by decide))
  calc
    _ = Nat.card {x // P x} * 2 ^ k * 2 ^ b := Nat.mul_right_comm _ _ _
    _ ≤ Fintype.card ι * Fintype.card α * 2 ^ b := Nat.mul_le_mul_right _ total
    _ = Fintype.card α * (Fintype.card ι * 2 ^ b) := by
      rw [Nat.mul_comm (Fintype.card ι), Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ cost

theorem rare_exists {α ι : Type} [Fintype α] [Fintype ι]
    {Q : ι → α → Prop} {k : ℕ} (bound : ∀ i, Rare (Q i) k)
    (cost : Fintype.card ι * 2 ^ b ≤ 2 ^ k) : Rare (fun x => ∃ i, Q i x) b :=
  rare_cover Q (fun _ hf => hf) bound cost

theorem rare_of_imp {α : Type} [Fintype α] {P Q : α → Prop} {k : ℕ}
    (hq : Rare Q k) (h : ∀ x, P x → Q x) (le : b ≤ k) : Rare P b := by
  have hc := Nat.card_le_card_of_injective (Subtype.map id h)
    (Subtype.map_injective h Function.injective_id)
  exact (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) le)).trans hq

/-- For every fixed `y`, translation by `s y` preserves the uniform law on `α`.
Thus a bound obtained by fixing `x` and varying `y` also holds for `E` on `α`. -/
theorem rare_translate [AddGroup α] [Nonempty β] {E : α → Prop}
    (s : β → α) (h : ∀ x, Rare (fun y => E (x + s y)) b) : Rare E b := by
  let P := fun (x : α) (y : β) => E (x + s y)
  let translate : (Σ x, {y // P x y}) → {x // E x} × β :=
    fun p => (⟨p.1 + s p.2.val, p.2.property⟩, p.2.val)
  have hsurj : Function.Surjective translate := by
    rintro ⟨⟨x, hx⟩, y⟩
    refine ⟨⟨x - s y, y, ?_⟩, Prod.ext (Subtype.ext ?_) rfl⟩
    · simpa only [P, sub_add_cancel] using hx
    · exact sub_add_cancel x (s y)
  have hcard := Nat.card_le_card_of_surjective translate hsurj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := β)] at hcard
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := β))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ hcard).trans (count_fibers P h)

end PolynomialSums
