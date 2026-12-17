module

public import PSFlatData
import PSRare

/-! Polynomial parities on rectangles with a lower bound on the dimension of the sumset. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem rare_preimage {α β : Type} [Fintype α] [Fintype β]
    [AddCommGroup α] [AddCommGroup β] (L : α → β)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsurj : Function.Surjective L)
    {P : β → Prop} {b : ℕ} (h : Rare P b) : Rare (fun x => P (L x)) b := by
  obtain ⟨r, hr⟩ := hsurj.hasRightInverse
  -- The image under L of the shifted input recovers y once L x is known.
  let shift : {x // P (L x)} × β → α × {y // P y} :=
    fun ⟨x, y⟩ => (x.val + r y, ⟨L x.val, x.property⟩)
  have hinj : Function.Injective shift := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj heq
    have hx : L x.val = L x'.val := congrArg Subtype.val hb
    have hy := congrArg L ha
    rw [hadd, hadd, hr y, hr y', hx] at hy
    obtain rfl := add_left_cancel hy
    exact Prod.ext (Subtype.ext (add_right_cancel ha)) rfl
  have hcount := Nat.card_le_card_of_injective shift hinj
  rw [Nat.card_prod, Nat.card_prod] at hcount
  unfold Rare at h ⊢
  rw [← Nat.card_eq_fintype_card] at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := β))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ hcount).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ h

private theorem parity_surjective {n D m : ℕ} {w : V m} (hw : w ≠ 0) :
    Function.Surjective (fun f : Fin m → Coeff n D => ∑ i, w i • f i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  have hone : w i = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hi
  intro p
  refine ⟨Pi.single i p, ?_⟩
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, hone, one_smul]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, smul_zero]
  · simp

/-- Each nonzero parity is uniform. A union over its exceptional events costs at most
one bit of the failure exponent per output coordinate. -/
theorem rare_exists_parity {n D m b : ℕ} (P : V m → Coeff n D → Prop)
    (h : ∀ a : V m, a ≠ 0 → Rare (P a) (m + b)) :
    Rare (fun f : Fin m → Coeff n D => ∃ a : V m, a ≠ 0 ∧ P a (∑ i, a i • f i)) b := by
  have hw : Fintype.card {w : V m // w ≠ 0} ≤ 2 ^ m := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp [V, F, ZMod.card]
  let Q := fun (w : {w : V m // w ≠ 0}) (f : Fin m → Coeff n D) =>
    P w.val (∑ i, w.val i • f i)
  have hQ : ∀ w, Rare (Q w) (m + b) := by
    intro w
    apply rare_preimage (fun f : Fin m → Coeff n D => ∑ i, w.val i • f i)
      _ (parity_surjective w.property) (h w.val w.property)
    intro f f'
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have bound := rare_exists (b := b) hQ (by rw [pow_add]; exact Nat.mul_le_mul_right _ hw)
  simpa only [Q, Subtype.exists, exists_prop] using bound

/-- A union over nonzero parities costs at most one bit per output coordinate. -/
theorem span_parity_of_tail (ht : SpanTail) : SpanParityTail := by
  intro d hd
  obtain ⟨C, hC, htail⟩ := ht d hd
  refine ⟨C, hC, ?_⟩
  intro n k r m b hk hkr hrn hn hb g
  refine rare_exists_parity (fun (a : V m) (f : Coeff n (d + 1)) =>
    SpanSplit k r (fun x y => eval f (x + y) + ∑ i, a i * g x y i)) ?_
  intro a _
  exact htail n k r (m + b) hk hkr hrn hn hb (fun x y => ∑ i, a i * g x y i)

variable {n D : ℕ}

private theorem small_monomial (s : Finset (Fin n)) (hs : s.card ≤ 2) (c : F) :
    ∃ (L : V n →ₗ[F] V n →ₗ[F] F) (r q : V n → F),
      ∀ x y, c * mon (x + y) s = L x y + r x + q y := by
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with h | h | h
  · obtain rfl := Finset.card_eq_zero.mp h
    exact ⟨0, fun _ => c, 0, by simp [mon]⟩
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨0, fun x => c * x i, fun y => c * y i, by simp [mon, mul_add]⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
    let e : Fin n → V n →ₗ[F] F := fun a => LinearMap.proj a
    refine ⟨c • ((e i).smulRight (e j) + (e j).smulRight (e i)),
      fun x => c * (x i * x j), fun y => c * (y i * y j), ?_⟩
    intro x y
    simp only [mon, Finset.prod_pair hij, Pi.add_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smulRight_apply, e, LinearMap.proj_apply, smul_eq_mul,
      add_mul, mul_add]
    ac_rfl

private theorem span_split_of_quadratic_on_pair {k r : ℕ} (f : Coeff n D)
    (A B : Finset (V n)) (hA : 2 ^ k ≤ A.card) (hB : 2 ^ k ≤ B.card)
    (hspan : SumSpan r A B)
    (hhigh : ∀ s : Term n D, 3 ≤ s.val.card →
      ∀ x ∈ A, ∀ y ∈ B, f s * mon (x + y) s.val = 0) :
    SpanSplit k r (fun x y => eval f (x + y)) := by
  have hterm (s : Term n D) :
      ∃ (L : V n →ₗ[F] V n →ₗ[F] F) (p q : V n → F),
        ∀ x ∈ A, ∀ y ∈ B, f s * mon (x + y) s.val = L x y + p x + q y := by
    by_cases hs : 3 ≤ s.val.card
    · refine ⟨0, 0, 0, ?_⟩
      intro x hx y hy
      simp [hhigh s hs x hx y hy]
    · obtain ⟨L, p, q, heq⟩ := small_monomial s.val (by omega) (f s)
      exact ⟨L, p, q, fun x _ y _ => heq x y⟩
  choose L p q heq using hterm
  refine ⟨A, B, ∑ s, L s, fun x => ∑ s, p s x, fun y => ∑ s, q s y, hA, hB, hspan, ?_⟩
  intro x hx y hy
  simp only [eval, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun s _ => heq s x hx y hy)

/-- If no nonzero parity splits, the active coefficients of degree at least three
on the coordinate pair distinguish all parities and bound the output length. -/
theorem span_ceiling_of_support (hg : FlatGeometry) (ha : ActiveSupport) : SpanParityCeiling := by
  intro d _ n k r m hkr hrn f hgood
  obtain ⟨hA, hB, hspan⟩ := hg n k r hkr hrn
  obtain ⟨hcount, hoff⟩ := ha n d k r 3 hkr hrn
  let T := activeTerms n (d + 1) k r 3
  let high : V m → ↥T → F := fun w s => (∑ i, w i • f i) s.val
  have hinj : Function.Injective high := by
    intro u v huv
    by_contra hne
    apply hgood
    refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    apply span_split_of_quadratic_on_pair _ _ _ hA.ge hB hspan
    intro s hs x hx y hy
    by_cases hst : s ∈ T
    · have hcoeff : (∑ i, u i • f i) s = (∑ i, v i • f i) s := congrFun huv ⟨s, hst⟩
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hcoeff, sub_self, zero_mul]
    · rw [hoff s hs hst x hx y hy, mul_zero]
  have hcard := Fintype.card_le_of_injective high hinj
  simp only [V, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe] at hcard
  have hm : m ≤ T.card := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  exact hm.trans hcount

end PolynomialSums
