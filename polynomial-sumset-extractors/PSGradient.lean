module

public import PolynomialSums

/-! Counting admissible lists of prescribed gradient hits. -/

public section
noncomputable section
open Classical Finset
namespace PolynomialSums

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

private theorem card_where (P : α → Prop) [DecidablePred P] :
    Nat.card {x // P x} = (univ.filter P).card :=
  Nat.subtype_card _ (by simp)

private theorem count_pairs (P : α → Prop) [DecidablePred P] (R : α → β → Prop) :
    Nat.card {p : α × β // P p.1 ∧ R p.1 p.2} =
      ∑ x ∈ univ.filter P, Nat.card {y // R x y} := by
  simp only [card_where, card_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [hx]

private theorem incidence_lower_bound (P : α → Prop) (A : β → Prop)
    [DecidablePred A] (H : β → α → Prop)
    {L : ℕ} (hmany : ∀ f, P f → L ≤ Nat.card {x // H x f ∧ A x}) :
    Nat.card {f // P f} * L ≤ ∑ x ∈ univ.filter A, Nat.card {f // H x f} := by
  let U := univ.filter P
  let W := univ.filter A
  rw [card_where]
  calc
    U.card * L = ∑ _f ∈ U, L := by simp
    _ ≤ ∑ f ∈ U, (W.filter fun x => H x f).card := by
      refine sum_le_sum fun f hf => ?_
      refine (hmany f (mem_filter.mp hf).2).trans_eq (Nat.subtype_card _ ?_)
      simp [W, and_comm]
    _ = ∑ x ∈ W, (U.filter (H x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ x ∈ W, Nat.card {f // H x f} := by
      refine sum_le_sum fun x _ => ?_
      rw [card_where]
      exact card_le_card (filter_subset_filter _ (subset_univ U))

private theorem relation_union_bound (A : ι → β → Prop) (T : β → β → Prop)
    {B : ℕ} (hcount : ∀ e, Nat.card {p : β × β // A e p.1 ∧ T p.1 p.2} ≤ B) :
    (∑ x ∈ univ.filter (fun x => ∃ e, A e x), Nat.card {z // T x z}) ≤
      Fintype.card ι * B := by
  let pairs (e : ι) := univ.filter (fun p : β × β => A e p.1 ∧ T p.1 p.2)
  rw [← count_pairs (fun x => ∃ e, A e x) T, card_where]
  calc
    _ ≤ (univ.biUnion pairs).card := by
      apply card_le_card
      intro p hp
      obtain ⟨⟨e, he⟩, ht⟩ := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨mem_univ _, he, ht⟩⟩
    _ ≤ ∑ e, (pairs e).card := card_biUnion_le
    _ ≤ ∑ _e : ι, B := by
      refine sum_le_sum fun e _ => ?_
      simpa only [pairs, card_where] using hcount e
    _ = Fintype.card ι * B := by simp

/-- Count incidences with lists that are admissible for at least one choice of rows. -/
private theorem incidence_bound (P : α → Prop) (A : ι → β → Prop)
    (H : β → α → Prop) (T : β → β → Prop) {L D B : ℕ}
    (hmany : ∀ f, P f → L ≤ Nat.card {x // H x f ∧ ∃ e, A e x})
    (hmoment : ∀ x, Nat.card {f // H x f} * D ≤ Fintype.card α * Nat.card {z // T x z})
    (hcount : ∀ e, Nat.card {p : β × β // A e p.1 ∧ T p.1 p.2} ≤ B) :
    Nat.card {f // P f} * L * D ≤ Fintype.card α * (Fintype.card ι * B) := by
  have hlower := incidence_lower_bound P (fun x => ∃ e, A e x) H hmany
  refine (Nat.mul_le_mul_right D hlower).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (relation_union_bound A T hcount))
  rw [sum_mul, mul_sum]
  exact sum_le_sum fun x _ => hmoment x

variable {d a k q b : ℕ}

private theorem spread_hit_set {R : V a → V a} {f : Coeff a (d + 1)}
    (hhit : Hits k R f) (hfree : ¬ Concentrated k R f) :
    ∃ S : Finset (V a), S.card = 2 ^ k ∧ Spread k S ∧ ∀ x ∈ S, grad f x = R x := by
  rw [Hits, card_where] at hhit
  obtain ⟨S, hS, hsize⟩ := exists_subset_card_eq hhit
  have hall : ∀ x ∈ S, grad f x = R x := fun x hx => (mem_filter.mp (hS hx)).2
  refine ⟨S, hsize, ?_, hall⟩
  intro T hT hcard
  exact lt_of_not_ge fun hdim => hfree ⟨T, hcard, hdim, fun x hx => hall x (hT hx)⟩

private theorem embedding_count (ha : 1 ≤ a) (had : a ≤ k ^ d) (hq : 16 * d ≤ q) :
    Fintype.card (Fin (a / 100) ↪ Fin a) ≤ 2 ^ (k * (a * q) / 16) := by
  calc
    _ ≤ Fintype.card (Fin (a / 100) → Fin a) :=
      Fintype.card_le_of_injective _ Function.Embedding.coe_injective
    _ = a ^ (a / 100) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ a ^ a := Nat.pow_le_pow_right ha (Nat.div_le_self _ _)
    _ ≤ ((2 ^ k) ^ d) ^ a :=
      Nat.pow_le_pow_left (had.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)) a
    _ = 2 ^ (k * d * a) := by rw [Nat.pow_mul 2 (k * d), Nat.pow_mul 2 k]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
      calc
        k * d * a * 16 = k * (a * (16 * d)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left k (Nat.mul_le_mul_left a hq)

private theorem cancel_list_count {n N E t u : ℕ}
    (hcount : n * 2 ^ (t / 2) * 2 ^ u ≤ N * (E * 2 ^ (u + t / 4)))
    (hE : E ≤ 2 ^ (t / 16)) (hb : 8 * b ≤ t) :
    n * 2 ^ b ≤ N := by
  have hbits : b + (t / 16 + (u + t / 4)) ≤ t / 2 + u := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := t / 16 + (u + t / 4)) (by decide : 0 < 2))
  rw [mul_assoc, ← Nat.pow_add]
  calc
    _ ≤ n * 2 ^ (t / 2 + u) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbits)
    _ = n * 2 ^ (t / 2) * 2 ^ u := by rw [Nat.pow_add, mul_assoc]
    _ ≤ _ := hcount.trans (by
      rw [Nat.pow_add 2 (t / 16)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE))

private theorem list_length_bound {M : ℕ} (hd : 2 ≤ d) (hM : 0 < M)
    (hq : 1 ≤ q) (hdiv : q = k ^ (d - 1) / M) (hb : 16 * M * b ≤ a * k ^ d) :
    8 * b ≤ k * (a * q) := by
  have hscale : k ^ (d - 1) ≤ M * (2 * q) := by
    have hlt : k ^ (d - 1) < M * (q + 1) := by rw [hdiv]; exact Nat.lt_mul_div_succ _ hM
    exact hlt.le.trans (Nat.mul_le_mul_left M (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hM)
  calc
    2 * M * (8 * b) = 16 * M * b := by
      rw [show 16 = 2 * 8 from rfl]
      ac_rfl
    _ ≤ a * k ^ d := hb
    _ = a * (k * k ^ (d - 1)) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    _ ≤ a * (k * (M * (2 * q))) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left k hscale)
    _ = 2 * M * (k * (a * q)) := by ac_rfl

/-- Outside the concentration event, each polynomial with many hits supplies many lists. -/
private theorem spread_tail (d : ℕ) (hd : 2 ≤ d) (hs : Selection d)
    (hr : RelationCount d) (hm : MomentBound d) :
    ∃ C : ℕ, 0 < C ∧ ∀ a k b : ℕ, 1 ≤ k → k ≤ a → C * a ≤ k ^ d →
      C * b ≤ a * k ^ d → ∀ R : V a → V a,
      Rare (fun f : Coeff a (d + 1) => Hits k R f ∧ ¬ Concentrated k R f) b := by
  obtain ⟨M, Ks, hM, select⟩ := hs
  obtain ⟨Kr, count⟩ := hr
  let K := Ks + Kr + 16 * d * M
  let C := K ^ d + 16 * M
  have hC : 0 < C := by unfold C; omega
  refine ⟨C, hC, ?_⟩
  intro a k b hk hka hCa hCb R
  have ha := hk.trans hka
  have had := (Nat.le_mul_of_pos_left a hC).trans hCa
  have hK : K ≤ k := by
    apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right C ha).trans hCa)
  dsimp [K] at hK
  let q := k ^ (d - 1) / M
  have hlarge : 16 * d ≤ q :=
    (Nat.le_div_iff_mul_le hM).mpr
      (le_trans (by omega : 16 * d * M ≤ k) (Nat.le_self_pow (by omega : d - 1 ≠ 0) k))
  have hq : 1 ≤ q := by omega
  have hMq : M * q ≤ k ^ (d - 1) := Nat.mul_div_le _ _
  have hsmall := (Nat.le_mul_of_pos_left q hM).trans hMq
  have hb : 8 * b ≤ k * (a * q) := by
    apply list_length_bound hd hM hq rfl
    exact (Nat.mul_le_mul_right b (Nat.le_add_left _ _)).trans hCb
  refine cancel_list_count (u := a * (a * q)) ?_ (embedding_count ha had hlarge) hb
  refine incidence_bound (fun f : Coeff a (d + 1) => Hits k R f ∧ ¬ Concentrated k R f)
    (fun (e : Fin (a / 100) ↪ Fin a) (X : Fin (a * q) → V a) =>
      Admissible d k q (project e X))
    (fun X f => ∀ i, grad f (X i) = R (X i)) (RelationAt d) ?_
    (fun X => hm a (a * q) X R) (count a k q (by omega) hka had hq hsmall)
  rintro f ⟨hhit, hfree⟩
  obtain ⟨S, hsize, hspread, hall⟩ := spread_hit_set hhit hfree
  refine (select a k q (by omega) hka had hq hMq S hsize hspread).trans ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_mono _ _ fun X hX => ⟨fun i => hall (X i) (hX.1 i), hX.2⟩

private theorem rare_split (P Q : α → Prop) (hQ : Rare Q (b + 1))
    (hrest : Rare (fun f => P f ∧ ¬ Q f) (b + 1)) : Rare P b := by
  have hsub : P ≤ fun f => Q f ∨ P f ∧ ¬ Q f :=
    fun f hf => (Classical.em (Q f)).imp_right fun h => ⟨hf, h⟩
  have hcard := (Fintype.card_subtype_mono _ _ hsub).trans (Fintype.card_subtype_or _ _)
  simp only [Rare, Nat.card_eq_fintype_card, Nat.pow_succ, ← mul_assoc] at hQ hrest
  rw [Rare, Nat.card_eq_fintype_card]
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [add_mul]
  omega

/-- A fixed prescription rarely agrees with the gradient on at least two to the power k inputs. -/
theorem gradient_tail_of_estimates (d : ℕ) (hd : 2 ≤ d) (hc : ConcentrationTail d)
    (hs : Selection d) (hr : RelationCount d) (hm : MomentBound d) : GradientTail d := by
  obtain ⟨Cc, hcpos, conc⟩ := hc
  obtain ⟨Cs, hspos, spread⟩ := spread_tail d hd hs hr hm
  let C := 2 * (Cc + Cs)
  refine ⟨C, by unfold C; omega, ?_⟩
  intro a k b hk hka hCa hCb R
  by_cases hb : b = 0
  · rw [Rare, hb, pow_zero, mul_one, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have ha : (Cc + Cs) * a ≤ k ^ d :=
    (Nat.mul_le_mul_right a (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans hCa
  have hbits : (Cc + Cs) * (b + 1) ≤ a * k ^ d := by
    calc
      _ ≤ (Cc + Cs) * (2 * b) := Nat.mul_le_mul_left _ (by omega)
      _ = C * b := by unfold C; ac_rfl
      _ ≤ _ := hCb
  rw [add_mul] at ha hbits
  exact rare_split _ _
    (conc a k (b + 1) hk hka (by omega) (by omega) R)
    (spread a k (b + 1) hk hka (by omega) (by omega) R)

end PolynomialSums
