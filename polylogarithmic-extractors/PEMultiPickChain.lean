module

public import PEMultiPickAbsolute

public section
noncomputable section

/-! # A product of centered tests only needs the full-support parity bound -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X : Type} [Fintype X] {d : ℕ} {p : X → ℝ} {C : ℝ}

private theorem centered_one {f : Word d → ℝ} (w : X → Word d)
    (hw : Weight f) (hz : avg f = 0) (hc : 0 ≤ C)
    (bias : ∀ r, r ≠ 0 → |∑ x, p x * phase r (w x)| ≤ C) :
    |∑ x, p x * f (w x)| ≤ C * 2^d := by
  let g (r : Word d) := Thick.hat f r * ∑ x, p x * phase r (w x)
  have e : (∑ x, p x * f (w x)) = ∑ r, g r := by
    simp_rw [Thick.inversion f, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    unfold g
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have b (r : Word d) : |g r| ≤ C := by
    by_cases hr : r = 0
    · subst r
      have z (y : Word d) : phase 0 y = 1 := by simp [phase,sign]
      simpa only [g,Thick.hat,z,mul_one,hz,zero_mul,abs_zero] using hc
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Thick.hat_abs hw r)).trans (bias r hr)
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => b r).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real,mul_comm]

theorem centered_product (w : I → X → Word d) (S : Finset I)
    (f : I → Word d → ℝ) (hf : ∀ i, Weight (f i)) (hz : ∀ i, avg (f i) = 0)
    (hc : 0 ≤ C)
    (bias : ∀ r : I → Word d, (∀ i ∈ S, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ S, phase (r i) (w i x)| ≤ C) :
    |∑ x, p x * ∏ i ∈ S, f i (w i x)| ≤ C * (2^d)^S.card := by
  induction S using Finset.induction_on generalizing p with
  | empty => simpa using bias 0 (by simp)
  | @insert i S hi ih =>
    let q x := p x * ∏ j ∈ S, f j (w j x)
    have eq (x : X) : p x * (∏ j ∈ insert i S, f j (w j x)) = q x * f i (w i x) := by
      rw [prod_insert hi]
      unfold q
      ac_rfl
    simp only [eq,card_insert_of_notMem hi,pow_succ,← mul_assoc]
    refine centered_one (w i) (hf i) (hz i) (by positivity) ?_
    intro s hs
    have sub : ∀ r : I → Word d, (∀ j ∈ S, r j ≠ 0) →
        |∑ x, p x * phase s (w i x) * ∏ j ∈ S, phase (r j) (w j x)| ≤ C := by
      intro r hr
      let v (j : I) := if j = i then s else r j
      have hv (j : I) (hj : j ∈ S) : v j = r j :=
        ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
      have hn : ∀ j ∈ insert i S, v j ≠ 0 := by
        intro j hj
        rcases mem_insert.mp hj with rfl | h
        · simpa [v] using hs
        rw [hv j h]
        exact hr j h
      have e (x : X) : p x * (∏ j ∈ insert i S, phase (v j) (w j x)) =
          p x * phase s (w i x) * ∏ j ∈ S, phase (r j) (w j x) := by
        rw [prod_insert hi,show v i = s from ite_eq_left rfl,← mul_assoc]
        exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [hv j hj])
      simpa only [e] using bias v hn
    exact le_trans (le_of_eq (congrArg abs (sum_congr rfl
      fun x _ => mul_right_comm (p x) _ (phase s (w i x))))) (ih sub)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Charging all collision witnesses to the same product of penalties -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X : Type} [Fintype X] {G H : Finset I} {A N : ℝ} {q p : X → ℝ}
  {D : I → X → ℝ}

@[expose] def bill (q : X → ℝ) (D : I → X → ℝ) (H : Finset I) :=
  ∑ x, q x * ∏ i ∈ H, D i x

theorem bill_floor (hq : Source q 0) (ha : 1 ≤ A)
    (hd : ∀ i x, (A⁻¹)^30 ≤ D i x) (H : Finset I) :
    (A⁻¹)^(30*H.card) ≤ bill q D H := by
  have pos := zero_lt_one.trans_le ha
  rw [← one_mul ((A⁻¹)^_),← hq.2.1,sum_mul]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hq.1 x)
  rw [pow_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hd i x)

theorem bill_charge (hq : Source q 0) (ha : 2 ≤ A) (hn : 1 ≤ N)
    (hd : ∀ i x, (A⁻¹)^30 ≤ D i x) (half : H.card ≤ 2*G.card)
    (hpq : ∀ x, p x ≤ q x)
    (discount : ∀ x, p x ≠ 0 → (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i x) :
    (∑ x, p x) * (A⁻¹)^(4*G.card) + N * (A⁻¹)^(79*G.card) ≤
      (A⁻¹)^G.card * ((1+N) * bill q D H) := by
  have h := one_le_two.trans ha
  have pos := zero_lt_one.trans_le h
  have low (x : X) : 0 ≤ ∏ i ∈ H, D i x :=
    prod_nonneg fun i _ => (by positivity : (0:ℝ) ≤ (A⁻¹)^30).trans (hd i x)
  have mass : (∑ x, p x) * (A⁻¹)^(3*G.card) ≤ bill q D H := by
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    by_cases hz : p x = 0
    · rw [hz,zero_mul]
      exact mul_nonneg (hq.1 _) (low _)
    exact mul_le_mul (hpq x) (discount x hz) (by positivity) (hq.1 x)
  have spare : (A⁻¹)^(78*G.card) ≤ bill q D H :=
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h)
      (by omega : 30*H.card ≤ 78*G.card)).trans (bill_floor hq h hd H)
  rw [show 4*G.card = 3*G.card + G.card by omega,
      show 79*G.card = 78*G.card + G.card by omega,
      pow_add,pow_add,← mul_assoc,← mul_assoc,← add_mul,mul_comm ((A⁻¹)^G.card),
      add_mul 1,one_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add mass
    (mul_le_mul_of_nonneg_left spare (zero_le_one.trans hn))) (by positivity)

variable {d : ℕ} {w : I → X → Word d} {f : I → Word d → ℝ}

theorem bill_full (hq : Source q 0) (ha : 2 ≤ A) (hn : 1 ≤ N)
    (hd : ∀ i x, (A⁻¹)^30 ≤ D i x) (hs : (A⁻¹)^50 * 2^d ≤ (A⁻¹)^16)
    (hf : ∀ i, Weight (f i)) (hz : ∀ i, avg (f i) = 0)
    (bias : ∀ r : I → Word d, (∀ i ∈ H, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ H, phase (r i) (w i x)| ≤ N * (A⁻¹)^(790*H.card)) :
    |∑ x, p x * ∏ i ∈ H, f i (w i x)| ≤ N * bill q D H := by
  have h := one_le_two.trans ha
  have pos := zero_lt_one.trans_le h
  have n := zero_le_one.trans hn
  refine (centered_product w H f hf hz (by positivity) bias).trans ?_
  rw [mul_assoc,show 790*H.card = 740*H.card + 50*H.card by omega,pow_add,mul_assoc,
    pow_mul _ 50,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ n
  have h₁ : (A⁻¹)^50 * 2^d ≤ 1 := hs.trans
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₁)).trans ?_
  exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h)
    (by omega : 30*H.card ≤ 740*H.card)).trans (bill_floor hq h hd H)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Summing all witnesses for a collision on a fixed half of the sites -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I X : Type} [Fintype X] {G H : Finset I} {A N μ : ℝ} {q p : X → ℝ}
  {D : I → X → ℝ} {d : ℕ}

theorem bad_sums (hq : Source q 0) (ha : 2 ≤ A) (hn : 1 ≤ N)
    (hd : ∀ i x, (A⁻¹)^30 ≤ D i x) (sub : G ⊆ H) (half : H.card ≤ 2*G.card)
    (cost : (A⁻¹)^50 * 2^d ≤ (A⁻¹)^16)
    (hμ : 0 < μ) (hm : μ ≤ 1/2) (rate : 2*μ + (A⁻¹)^16 ≤ (A⁻¹)^9)
    (w : I → X → Word d) (B : I → Finset (Word d))
    (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (event : Finset I → X → ℝ)
    (cover : ∀ x, |p x| ≤ ∑ V ∈ G.powerset, event V x)
    (pos : ∀ V ∈ G.powerset, ∀ x, 0 ≤ event V x)
    (dom : ∀ V ∈ G.powerset, ∀ x, event V x ≤ q x)
    (disc : ∀ V ∈ G.powerset, ∀ x, event V x ≠ 0 →
      (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i x)
    (bias : ∀ V ∈ G.powerset, ∀ U ⊆ G, U.Nonempty →
      ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, event V x * ∏ i ∈ U, phase (r i) (w i x)| ≤ N * (A⁻¹)^(790*U.card)) :
    |∑ x, p x * ∏ i ∈ H, markCenter μ (B i) (w i x)| ≤ (1+N) * bill q D H := by
  have h := one_le_two.trans ha
  have na := zero_lt_one.trans_le h
  have nn := zero_lt_one.trans_le hn
  let z (i : I) (x : X) := |markCenter μ (B i) (w i x)|
  have step (x : X) : |p x * ∏ i ∈ H, markCenter μ (B i) (w i x)| ≤
      ∑ V ∈ G.powerset, event V x * ∏ i ∈ G, z i x := by
    rw [abs_mul,abs_prod,← sum_mul]
    exact mul_le_mul (cover x) (prod_le_prod_of_subset_of_le_one₀ sub
      (fun _ _ => abs_nonneg _) (fun _ _ _ => markCenter_weight hμ hm _ _))
      (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (cover x))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => step x).trans ?_)
  rw [sum_comm]
  refine (sum_le_sum fun V hv => (absolute_bound (pos V hv) h nn cost hμ hm rate w B hb G
    (bias V hv)).trans (bill_charge hq ha hn hd half (dom V hv) (disc V hv))).trans ?_
  have low := bill_floor hq h hd H
  have bn : 0 ≤ bill q D H := (by positivity : (0:ℝ) ≤ (A⁻¹)^(30*H.card)).trans low
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc,← mul_pow]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (by rw [← div_eq_mul_inv,div_le_one₀ na]; exact ha))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Adding the crowded and uncrowded parts of a product comparison -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I X : Type} [Fintype X] {G H : Finset I} {A N μ : ℝ} {q p : X → ℝ}
  {D : I → X → ℝ} {d : ℕ}

theorem empty_charge (hq : Source q 0) (hp : ∀ x, 0 ≤ p x) (dom : ∀ x, p x ≤ q x)
    (hn : 1 ≤ N) (z : I → X → ℝ) (D : I → X → ℝ) :
    |∑ x, p x * ∏ i ∈ (∅ : Finset I), z i x| ≤ 3*N * bill q D ∅ := by
  simp only [prod_empty,mul_one,bill,hq.2.1,abs_of_nonneg (sum_nonneg fun x _ => hp x)]
  exact (sum_le_sum fun x _ => dom x).trans (hq.2.1.trans_le (by linarith))

theorem envelope (hq : Source q 0) (ha : 2 ≤ A) (hn : 1 ≤ N)
    (hd : ∀ i x, (A⁻¹)^30 ≤ D i x) (sub : G ⊆ H) (half : H.card ≤ 2*G.card)
    (cost : (A⁻¹)^50 * 2^d ≤ (A⁻¹)^16)
    (hμ : 0 < μ) (hm : μ ≤ 1/2) (rate : 2*μ + (A⁻¹)^16 ≤ (A⁻¹)^9)
    (w : I → X → Word d) (B : I → Finset (Word d))
    (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (M : X → Prop) (event : Finset I → X → ℝ)
    (cover : ∀ x, |if M x then 0 else p x| ≤ ∑ V ∈ G.powerset, event V x)
    (pos : ∀ V ∈ G.powerset, ∀ x, 0 ≤ event V x)
    (dom : ∀ V ∈ G.powerset, ∀ x, event V x ≤ q x)
    (disc : ∀ V ∈ G.powerset, ∀ x, event V x ≠ 0 →
      (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i x)
    (bias : ∀ V ∈ G.powerset, ∀ U ⊆ G, U.Nonempty →
      ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, event V x * ∏ i ∈ U, phase (r i) (w i x)| ≤ N * (A⁻¹)^(790*U.card))
    (many : ∀ r : I → Word d, (∀ i ∈ H, r i ≠ 0) →
      |∑ x, (if M x then p x else 0) * ∏ i ∈ H, phase (r i) (w i x)| ≤
        N * (A⁻¹)^(790*H.card)) :
    |∑ x, p x * ∏ i ∈ H, markCenter μ (B i) (w i x)| ≤ 3*N * bill q D H := by
  have full := bill_full hq ha hn hd cost (fun i => markCenter_weight hμ hm (B i))
    (fun i => markCenter_mean (hb i)) many
  have rest := bad_sums hq ha hn hd sub half cost hμ hm rate w B hb event
    cover pos dom disc bias
  have he (x : X) : p x * (∏ i ∈ H, markCenter μ (B i) (w i x)) =
      (if M x then p x else 0) * (∏ i ∈ H, markCenter μ (B i) (w i x)) +
      (if M x then 0 else p x) * (∏ i ∈ H, markCenter μ (B i) (w i x)) := by
    by_cases h : M x <;> simp [h]
  simp only [he,sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add full rest).trans ?_)
  have h := one_le_two.trans ha
  have pos := zero_lt_one.trans_le h
  have bn : 0 ≤ bill q D H :=
    (by positivity : (0:ℝ) ≤ (A⁻¹)^(30*H.card)).trans (bill_floor hq h hd H)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) bn

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing pointwise envelopes through products of affine factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X I : Type} [Fintype X] {p q : X → ℝ} {z D : I → X → ℝ}
  {C : ℝ} {S : Finset I}

/-- The majorant uses the same underlying law for all active sets. The
individual penalties may depend on the sampled input. -/
@[expose] def covered (p q : X → ℝ) (z D : I → X → ℝ) (S : Finset I) (C : ℝ) : Prop :=
  ∀ U ⊆ S, |∑ x, p x * ∏ i ∈ U, z i x| ≤ C * ∑ x, q x * ∏ i ∈ U, D i x

theorem covered.activate {i : I} (hi : i ∉ S) (h : covered p q z D (insert i S) C) :
    covered (fun x => p x * z i x) (fun x => q x * D i x) z D S C := by
  intro U hu
  have fresh : i ∉ U := notMem_mono hu hi
  simpa only [prod_insert fresh,mul_assoc] using h (insert i U) (insert_subset_insert i hu)

/-- Replace each centered factor by its penalty, retaining the constant
coefficient where a cell was selected twice. -/
theorem covered.product (h : covered p q z D S C) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 1) :
    |∑ x, p x * ∏ i ∈ S, (a i + b i * z i x)| ≤
      C * ∑ x, q x * ∏ i ∈ S, (a i + D i x) := by
  induction S using Finset.induction_on generalizing p q with
  | empty => simpa using h ∅ (empty_subset _)
  | @insert i S hi ih =>
    have stay := ih (p := p) (q := q)
      (fun U hu => h U (hu.trans (subset_insert ..)))
    have take := ih (h.activate hi)
    let F (x : X) := ∏ j ∈ S, (a j + b j * z j x)
    let G (x : X) := ∏ j ∈ S, (a j + D j x)
    have lhs (x : X) : p x * ∏ j ∈ insert i S, (a j + b j * z j x) =
        a i * (p x * F x) + b i * (p x * z i x * F x) := by
      rw [prod_insert hi]
      unfold F
      ring
    have rhs (x : X) : q x * ∏ j ∈ insert i S, (a j + D j x) =
        a i * (q x * G x) + q x * D i x * G x := by
      rw [prod_insert hi]
      unfold G
      ring
    simp only [lhs,rhs,sum_add_distrib,← mul_sum,mul_add C,mul_left_comm C (a i)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (ha i)]
      exact mul_le_mul_of_nonneg_left stay (ha i)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans take

end PolylogExtractors.Mosaic.Joint

end

/-! ## Pairing two admissible paths on the product source -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ} {P Q H G : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)} {D : κ → X × Y → ℝ}

@[expose] def both (p : X → ℝ) (q : Y → ℝ) (z : X × Y) := p z.1 * q z.2

theorem both_source (hp : Source p 0) (hq : Source q 0) : Source (both p q) 0 := by
  refine ⟨fun z => mul_nonneg (hp.1 z.1) (hq.1 z.2),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [both,← mul_sum,hq.2.1,mul_one,hp.2.1]
  intro z
  exact (mul_le_of_le_one_right (hp.1 z.1) (by simpa using hq.2.2 z.2)).trans (hp.2.2 z.1)

theorem chain (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (low : ∀ i z, ((radix k)⁻¹)^30 ≤ D i z)
    (hit : ∀ z : X × Y, Function.Injective (F z.1 + L z.2) → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → (radix k)⁻¹ ≤ D i z)
    (hP : Set.InjOn tag ↑P) (hQ : Set.InjOn tag ↑Q)
    (nonempty : H.Nonempty) (sub : H ⊆ P ∪ Q) (path : G ⊆ P)
    (inc : G ⊆ H) (half : G.card = (H.card+1)/2) :
    |∑ z, paired p q a b F L P Q z *
      ∏ i ∈ H, markCenter μ (B i) (read mul c π tag a b i z)| ≤
      3 * Fintype.card (I → I) * bill (both p q) D H := by
  have law := both_source hp hq
  have hn : 1 ≤ (Fintype.card (I → I) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (I → I) from ⟨id⟩)
  have inj : Set.InjOn tag ↑G := hP.mono path
  let p' := paired p q a b F L P Q
  have pos (z : X × Y) : 0 ≤ p' z := ite_nonneg (law.1 z) le_rfl
  have dom (z : X × Y) : p' z ≤ both p q z := by
    unfold p' paired sectionWeight
    split
    · exact le_rfl
    exact law.1 z
  have rare (z : X × Y) (h : p' z ≠ 0) := hit z
    (show Function.Injective (F z.1 + L z.2) from by
      unfold p' paired sectionWeight at h
      split at h
      · next he => exact he.2.2
      exact False.elim (h rfl))
  have ha := radix_large hk
  refine envelope law ha hn low inc (by omega) (radix_cost hk hd) hμ hm (radix_rate hk rate)
    _ _ hb (loose G H tag a b) (witnessMass tag G H a b p')
    (witnesses_cover hP hQ path sub pos) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ z => ite_nonneg (pos z) le_rfl
  · intro V _ z
    unfold witnessMass
    split
    · exact dom z
    exact law.1 z
  · exact fun V _ => witnesses_discount (one_le_two.trans ha) low rare inj inc (by omega) V
  · exact fun V _ U => witness_parity hc onto he room wide hp hq (Or.inl path) inj V U
  exact loose_parity hc onto he room wide hp hq nonempty (Or.inl path) inc half

end PolylogExtractors.Mosaic.Joint

end
