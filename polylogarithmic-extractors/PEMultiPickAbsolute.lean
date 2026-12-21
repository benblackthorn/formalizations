module

public import PEMultiPickCollision

public section
noncomputable section

/-! # Every collision witness uses one equality of separate labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y : Type} [DecidableEq I] {G H P Q V : Finset I} {e f l : ℕ}
  {tag : I → Word (e/2)} {a : X → I → Site e f l} {b : Y → I → Site e f l}

@[expose] def difLeft (tag : I → Word (e/2)) (H V : Finset I)
    (a : X → I → Site e f l) (x : X) (i : V) :=
  (a x (partner tag H i.val)).1 - (a x i.val).1

@[expose] def difRight (tag : I → Word (e/2)) (H V : Finset I)
    (b : Y → I → Site e f l) (y : Y) (i : V) :=
  (b y i.val).1 - (b y (partner tag H i.val)).1

theorem meets_eq {x : X} {y : Y} :
    difLeft tag H V a x = difRight tag H V b y ↔ meets tag H V (a x) (b y) := by
  simp only [funext_iff,difLeft,difRight,sub_eq_sub_iff_add_eq_add,Subtype.forall,meets]
  exact forall_congr' fun i => forall_congr' fun _ => by rw [add_comm (b y i).1 (a x i).1]

@[expose] def witnessMass (tag : I → Word (e/2)) (G H : Finset I)
    (a : X → I → Site e f l) (b : Y → I → Site e f l)
    (p : X × Y → ℝ) (V : Finset I) (z : X × Y) :=
  if candidates tag G H V ∧ meets tag H V (a z.1) (b z.2) then p z else 0

variable {p q : X × Y → ℝ} {D : I → X × Y → ℝ} {A : ℝ}

theorem witnesses_cover (hp : Set.InjOn tag ↑P) (hq : Set.InjOn tag ↑Q)
    (hp' : G ⊆ P) (sub : H ⊆ P ∪ Q) (pos : ∀ z, 0 ≤ p z) (z : X × Y) :
    |if loose G H tag a b z then (0:ℝ) else p z| ≤
      ∑ V ∈ G.powerset, witnessMass tag G H a b p V z := by
  have nn (V : Finset I) (_ : V ∈ G.powerset) : 0 ≤ witnessMass tag G H a b p V z :=
    ite_nonneg (pos _) le_rfl
  split
  · rw [abs_zero]
    exact sum_nonneg nn
  next bad =>
    obtain ⟨V,hv,hit⟩ := not_loose hp hq hp' sub bad
    rw [abs_of_nonneg (pos z)]
    exact le_trans (ite_eq_left hit).symm.le (single_le_sum nn hv)

theorem witnesses_discount (ha : 1 ≤ A) (low : ∀ i z, (A⁻¹)^30 ≤ D i z)
    (hit : ∀ z, p z ≠ 0 → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → A⁻¹ ≤ D i z)
    (inj : Set.InjOn tag ↑G) (sub : G ⊆ H) (half : H.card ≤ 2*G.card)
    (V : Finset I) (z : X × Y) (hv : witnessMass tag G H a b p V z ≠ 0) :
    (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i z := by
  unfold witnessMass at hv
  split at hv
  · next h =>
      obtain ⟨hc,hm⟩ := h
      obtain ⟨hs,eq⟩ := double_witness (inj.mono (by exact hc.1)) (hc.1.trans sub) hc.2.2
      refine discount_mul ha (fun i => low i z) half hs ?_ ?_
      · rw [eq]
        have := hc.2.1
        omega
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨_,ne,he⟩ := hc.2.2 i hi
        exact hit z hv _ _ (Ne.symm ne) he.symm (hm i hi).symm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨_,ne,he⟩ := hc.2.2 j hj
      exact hit z hv _ _ ne he (hm j hj)
  exact False.elim (hv rfl)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A common radix for the cell penalties -/

section

namespace PolylogExtractors.Mosaic.Joint

@[expose] def radix (a : ℕ) := (2:ℝ)^(a/10)

variable {n a d e g u : ℕ} {μ : ℝ}

theorem radix_size (h : IndexRange n a) : (n:ℝ)^20 ≤ radix a := by
  have le : lostBits a ≤ a/10 := Nat.div_le_div_left (by unfold slackDen; decide) (by decide)
  unfold radix
  exact_mod_cast h.reserve.trans (Nat.pow_le_pow_right (by decide : 0 < 2) le)

theorem radix_large (h : IndexRange n a) : 2 ≤ radix a :=
  le_trans (by exact_mod_cast (show 2 ≤ n^20 by
    have := h.large
    exact (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))) (radix_size h)

theorem radix_cost (h : IndexRange n a) (hd : d ≤ 3*a) :
    (radix a)⁻¹^50 * 2^d ≤ (radix a)⁻¹^16 := by
  have width := h.scale
  unfold slackDen at width
  have dif : 16*(a/10) + d ≤ 50*(a/10) := by omega
  rw [radix,inv_pow,inv_pow,← pow_mul,← pow_mul,inv_mul_le_iff₀ (by positivity),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem radix_rate (h : IndexRange n a) (hm : (2:ℝ)^a * μ ≤ a) :
    2 * μ + (radix a)⁻¹^16 ≤ (radix a)⁻¹^9 := by
  have hi := radix_large h
  have pos : 0 < radix a := lt_of_lt_of_le zero_lt_two hi
  have h₁ : 4 * (a:ℝ) ≤ radix a := by
    refine le_trans ?_ (radix_size h)
    have le : 4*a ≤ n^20 :=
      (Nat.mul_le_mul (by have := h.large; omega) h.small).trans
        ((sq n).ge.trans (Nat.pow_le_pow_right (by have := h.large; omega) (by decide)))
    exact_mod_cast le
  have h₂ : 4 * (radix a)^9 * μ ≤ 1 := by
    have eq : 4 * (radix a)^9 * μ ≤ (radix a)⁻¹ * (4 * (a:ℝ)) := by
      rw [le_inv_mul_iff₀ pos]
      have h₃ : radix a ^ 10 * μ ≤ a := by
        have pow : radix a ^ 10 ≤ (2:ℝ)^a := by
          rw [radix,← pow_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.div_mul_le_self a 10)
        rcases le_total μ 0 with le|le
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) le).trans (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_right pow le).trans hm
      linarith only [h₃]
    exact eq.trans ((inv_mul_le_iff₀ pos).mpr (by simpa only [mul_one] using h₁))
  have h₄ : 2*(radix a)⁻¹^16 ≤ (radix a)⁻¹^9 := by
    rw [inv_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ radix a ^ 9)).trans
      (by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by decide))
  have h₅ : 4 * μ ≤ (radix a)⁻¹^9 := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    linarith only [h₂]
  linarith only [h₄,h₅]

theorem radix_tag (he : 318*(a:ℝ) ≤ tagSlack*e) (hu : u ≤ 2*g) :
    tagError g e ≤ (radix a)⁻¹^(790*u) := by
  rw [tagError,radix,inv_pow,← pow_mul,← Real.rpow_natCast,← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h₁ : a/10 * (790*u) ≤ 158*a*g := by
    calc
      _ = (a/10 * 10) * (79*u) := by ring
      _ ≤ a * (79*(2*g)) := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ hu)
      _ = _ := by ring
  have h₂ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg g)
  have h₃ : (((a/10 * (790*u):ℕ)) : ℝ) ≤ (158:ℝ) * a * g := by exact_mod_cast h₁
  linarith only [h₂,h₃,mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg g)]

end PolylogExtractors.Mosaic.Joint

end

/-! ## The two parity estimates for a fixed pair of passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k : ℕ} {p : X → ℝ} {q : Y → ℝ} {P Q H G : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A}

@[expose] def paired (p : X → ℝ) (q : Y → ℝ) (a : X → κ → Site e f l)
    (b : Y → κ → Site e f l) (F : X → I → A) (L : Y → I → A) (P Q : Finset κ) :=
  sectionWeight p q (crossing (cellChecks p a) P Q) (crossing (cellChecks q b) P Q) F L

theorem loose_parity (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hp : Source p 0) (hq : Source q 0)
    (nonempty : H.Nonempty) (path : G ⊆ P ∨ G ⊆ Q)
    (sub : G ⊆ H) (half : G.card = (H.card+1)/2)
    (r : κ → Word d) (hr : ∀ i ∈ H, r i ≠ 0) :
    |∑ z, (if loose G H tag a b z then paired p q a b F L P Q z else 0) *
      ∏ i ∈ H, phase (r i) (read mul c π tag a b i z)| ≤
      Fintype.card (I → I) * ((radix k)⁻¹)^(790*H.card) := by
  have box := parity_box hc onto nonempty path half
    ((Nat.succ_le_succ (card_le_univ _)).trans room) sub he tag a b hp hq
    (loose G H tag a b) (single_same (tag := tag) (A := a) (B := b) sub)
    (fun _ _ h => h) r hr
  have h := probe (f := F) (g := L) box (fun _ => ()) (fun _ => ()) (loose G H tag a b)
    (fun z => ∏ i ∈ H, phase (r i) (read mul c π tag a b i z)) (fun _ _ => rfl)
  simp only [and_true] at h
  exact h.trans (mul_le_mul_of_nonneg_left (radix_tag wide (by omega)) (Nat.cast_nonneg _))

theorem witness_parity (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hp : Source p 0) (hq : Source q 0) (path : G ⊆ P ∨ G ⊆ Q) (inj : Set.InjOn tag ↑G)
    (V U : Finset κ) (hu : U ⊆ G) (hn : U.Nonempty)
    (r : κ → Word d) (hr : ∀ i ∈ U, r i ≠ 0) :
    |∑ z, witnessMass tag G H a b (paired p q a b F L P Q) V z *
      ∏ i ∈ U, phase (r i) (read mul c π tag a b i z)| ≤
      Fintype.card (I → I) * ((radix k)⁻¹)^(790*U.card) := by
  obtain ⟨R,sub,eq⟩ := exists_subset_card_eq
    (show (U.card+1)/2 ≤ U.card by omega)
  have hs : R ⊆ P ∨ R ⊆ Q := path.imp (fun h => sub.trans (hu.trans h))
    (fun h => sub.trans (hu.trans h))
  have many (x : X) (y : Y) (_ : candidates tag G H V) :
      R.card ≤ 100 * (R.filter (singleAt tag U (a x) (b y))).card := by
    have all : R.filter (singleAt tag U (a x) (b y)) = R := filter_true_of_mem fun i hi k hk he _ =>
      inj (hu hk) (hu (sub hi)) he
    rw [all]
    omega
  have box := parity_box hc onto hn hs eq
    ((Nat.succ_le_succ (card_le_univ _)).trans room) sub he tag a b hp hq
    (fun _ => candidates tag G H V) (fun _ _ _ _ _ _ => Iff.rfl) many r hr
  have h := probe (f := F) (g := L) box (difLeft tag H V a) (difRight tag H V b)
    (fun _ => candidates tag G H V)
    (fun z => ∏ i ∈ U, phase (r i) (read mul c π tag a b i z)) (fun _ _ => rfl)
  simp only [meets_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (radix_tag wide (by omega)) (Nat.cast_nonneg _))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Interpolating parity estimates with the probability of a collision pattern -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {X I : Type} [Fintype X] {d : ℕ} {p : X → ℝ} {C δ γ : ℝ}

/-- The existing parity comparison rescaled to an unnormalized signed measure. -/
theorem local_product (w : I → X → Word d) (S : Finset I)
    (f : I → Word d → ℝ) (hf : ∀ i, Weight (f i))
    (hc : 0 < C) (hd : 0 ≤ δ) (cost : δ * 2^d ≤ γ)
    (mass : |∑ x, p x| ≤ C)
    (bias : ∀ U ⊆ S, U.Nonempty → ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ U, phase (r i) (w i x)| ≤ C * δ ^ U.card) :
    |∑ x, p x * ∏ i ∈ S, f i (w i x)| ≤ C * (∏ i ∈ S, (|avg (f i)| + γ)) := by
  have total : |∑ x, p x / C| ≤ 1 := by
    rw [← sum_div,abs_div,abs_of_pos hc,div_le_one₀ hc]
    exact mass
  have other : ∀ U ⊆ S, U.Nonempty → ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x / C * ∏ i ∈ U, phase (r i) (w i x)| ≤ δ ^ U.card := by
    intro U hu hn r hr
    simp only [div_mul_eq_mul_div,← sum_div,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    exact (bias U hu hn r hr).trans_eq (mul_comm ..)
  have h := parity_product_bound f hf hd cost total other
  simp only [div_mul_eq_mul_div,← sum_div,abs_div,abs_of_pos hc,div_le_iff₀ hc] at h
  exact h.trans_eq (mul_comm ..)

variable {g u : ℕ} {A P N t : ℝ}

/-- A is a power of two with ten times as many bits in the row alphabet.
For small supports only the event mass is used. -/
theorem interpolate (ha : 1 ≤ A) (hn : 0 ≤ N) (hp : 0 ≤ P)
    (h₁ : t ≤ P) (h₂ : t ≤ N * (A⁻¹)^(790*u)) :
    t ≤ (P*A^(5*g) + N*(A⁻¹)^(70*g)) * ((A⁻¹)^50)^u := by
  have pos := lt_of_lt_of_le zero_lt_one ha
  rw [← pow_mul,add_mul]
  by_cases h : 10*u ≤ g
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc,inv_pow,← div_eq_mul_inv]
    exact h₁.trans (le_mul_of_one_le_right hp ((one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ ha (by omega))))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc,← pow_add]
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha) (by omega)) hn)

theorem absolute_center {μ : ℝ} {B : Finset (Word d)}
    (hμ : 0 < μ) (hm : μ ≤ 1/2) (hb : (B.card : ℝ) = μ * 2^d) :
    |avg (fun y => |markCenter μ B y|)| = 2 * μ := by
  have eq (y : Word d) : |markCenter μ B y| =
      markCenter μ B y + 2 * (if y ∈ B then 1 else 0) := by
    by_cases h : y ∈ B
    · rw [markCenter_hit (by linarith) h,ite_eq_left h]
      norm_num
    rw [markCenter_miss h,ite_eq_right h,mul_zero,add_zero]
    exact abs_of_nonneg (div_nonneg hμ.le (by linarith))
  have hit : avg (fun y => if y ∈ B then (1 : ℝ) else 0) = μ := by
    rw [avg, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one, TV.card_real, hb, mul_div_cancel_right₀ _ (by positivity)]
  simp_rw [eq,Avg.add,Avg.cmul,markCenter_mean hb,zero_add,hit,abs_of_pos (by positivity : 0 < 2*μ)]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Absolute values of cell factors on an exceptional pattern -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {X I : Type} [Fintype X] {d : ℕ} {p : X → ℝ} {μ A N : ℝ}

theorem trivial_phase (hp : ∀ x, 0 ≤ p x) (w : I → X → Word d) (S : Finset I)
    (r : I → Word d) :
    |∑ x, p x * ∏ i ∈ S, phase (r i) (w i x)| ≤ ∑ x, p x := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have eq : ∏ i ∈ S, |phase (r i) (w i x)| = 1 := by
    refine prod_eq_one fun i _ => ?_
    unfold phase sign
    split <;> simp
  rw [abs_mul,abs_prod,eq,mul_one,abs_of_nonneg (hp x)]

theorem absolute_bound (hp : ∀ x, 0 ≤ p x)
    (ha : 1 ≤ A) (hn : 0 < N) (hs : (A⁻¹)^50 * 2^d ≤ (A⁻¹)^16)
    (hμ : 0 < μ) (hm : μ ≤ 1/2) (rate : 2*μ + (A⁻¹)^16 ≤ (A⁻¹)^9)
    (w : I → X → Word d) (B : I → Finset (Word d))
    (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d) (G : Finset I)
    (bias : ∀ U ⊆ G, U.Nonempty → ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ U, phase (r i) (w i x)| ≤ N * (A⁻¹)^(790*U.card)) :
    ∑ x, p x * ∏ i ∈ G, |markCenter μ (B i) (w i x)| ≤
      (∑ x, p x) * (A⁻¹)^(4*G.card) + N * (A⁻¹)^(79*G.card) := by
  have pos := lt_of_lt_of_le zero_lt_one ha
  let P := ∑ x, p x
  have hz : 0 ≤ P := sum_nonneg fun x _ => hp x
  let C := P * A^(5*G.card) + N * (A⁻¹)^(70*G.card)
  have hc : 0 < C := by unfold C; positivity
  have hP : |P| ≤ C := by
    rw [abs_of_nonneg hz]
    exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_right hz (one_le_pow₀ ha)) (by positivity)
  let f (i : I) (y : Word d) := |markCenter μ (B i) y|
  have hf : ∀ i, Weight (f i) := fun i y => by
    rw [show f i y = |markCenter μ (B i) y| from rfl,abs_abs]
    exact markCenter_weight hμ hm _ _
  have hl := local_product w G f hf hc (by positivity) hs hP
    (fun U hu he r hr => interpolate ha hn.le hz (trivial_phase hp w U r) (bias U hu he r hr))
  have prod : (∏ i ∈ G, (|avg (f i)| + (A⁻¹)^16)) ≤ ((A⁻¹)^9)^G.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    unfold f
    rw [absolute_center hμ hm (hb i)]
    exact rate
  refine le_trans (le_abs_self _) (hl.trans ((mul_le_mul_of_nonneg_left prod hc.le).trans_eq ?_))
  unfold C
  rw [← pow_mul,add_mul,mul_assoc,mul_assoc N,← pow_add,
    show 9*G.card = 5*G.card + 4*G.card by omega,pow_add _ (5*G.card),inv_pow _ (5*G.card),
    ← mul_assoc (A^_),mul_inv_cancel₀ (by positivity),one_mul]
  rw [show 70*G.card + (5*G.card + 4*G.card) = 79*G.card by omega]

end PolylogExtractors.Mosaic.Joint

end
