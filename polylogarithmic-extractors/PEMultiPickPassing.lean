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

/-- Sum of the penalty products on `H` over inputs weighted by `q`. -/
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

/-- Weight assigned by the product law to a pair of outcomes. -/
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

/-! # Expanding an overlap between two passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X : Type} [Fintype X] [DecidableEq I] {S T : Finset I} {z D : I → X → ℝ}
  {p q : X → ℝ} {C ρ : ℝ}

/-- The overlap contributes a constant term and a centered term. -/
@[expose] def overlap (ρ : ℝ) (S T : Finset I) (i : I) : ℝ :=
  if i ∈ S ∩ T then ρ else 0

/-- Product of penalties over the path union, adding `ρ` at shared sites. -/
@[expose] def pairCost (ρ : ℝ) (S T : Finset I) (d : I → ℝ) :=
  ∏ i ∈ S ∪ T, (overlap ρ S T i + d i)

theorem covered.pair (h : covered p q z D (S ∪ T) C)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (square : ∀ i x, z i x ^ 2 = ρ + (ρ-1)*z i x) :
    |∑ x, p x * (∏ i ∈ S, z i x) * ∏ i ∈ T, z i x| ≤
      C * ∑ x, q x * pairCost ρ S T (fun i => D i x) := by
  let b (i : I) := if i ∈ S ∩ T then ρ-1 else 1
  have ha (i : I) : 0 ≤ overlap ρ S T i := ite_nonneg lo le_rfl
  have hb (i : I) : |b i| ≤ 1 := by
    unfold b
    split
    · rw [abs_le]
      constructor <;> linarith
    simp
  have e (x : X) : (∏ i ∈ S, z i x) * (∏ i ∈ T, z i x) =
      ∏ i ∈ S ∪ T, (overlap ρ S T i + b i * z i x) := by
    have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
    have eq := prod_ite_mem (S ∪ T) (S ∩ T) (fun i => z i x)
    rw [inter_eq_right.mpr sub] at eq
    rw [← prod_union_inter,← eq,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hm : i ∈ S ∩ T
    · rw [overlap,ite_eq_left hm,ite_eq_left hm,← sq,square]
      simp only [b,hm,↓reduceIte]
    simp only [overlap,b,hm,↓reduceIte,one_mul,zero_add,mul_one]
  simp only [mul_assoc (p _),e]
  exact h.product _ _ ha hb

end PolylogExtractors.Mosaic.Joint

end

/-! ## Summing the pointwise cost over the two paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} [Fintype I] [DecidableEq I] {ρ μ : ℝ} {d : I → ℝ}

private theorem pair_sum (S : Finset I) (ρ : ℝ) (d : I → ℝ) :
    ∑ T : Finset I, pairCost ρ S T d =
      ∏ i, if i ∈ S then ρ + d i + d i else d i + 1 := by
  let f := fun i => if i ∈ S then ρ + d i else d i
  let g := fun i => if i ∈ S then d i else 1
  have eq (T : Finset I) : pairCost ρ S T d = ∏ i, if i ∈ T then f i else g i := by
    have h := prod_ite_mem univ (S ∪ T) (fun i => overlap ρ S T i + d i)
    rw [univ_inter] at h
    rw [pairCost,← h]
    refine prod_congr rfl fun i _ => ?_
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht,f,g,overlap]
  simp_rw [eq]
  rw [Amplify.sum_choices f g]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [f,g,hi]

theorem all_pairs (ρ : ℝ) (d : I → ℝ) :
    (∑ S : Finset I, ∑ T : Finset I, pairCost ρ S T d) = ∏ i, (1 + ρ + 3*d i) := by
  simp_rw [pair_sum]
  rw [Amplify.sum_choices (fun i => ρ + d i + d i) (fun i => d i + 1)]
  exact prod_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem pair_nonneg (h : 0 ≤ ρ) (hd : ∀ i, 0 ≤ d i) (S T : Finset I) :
    0 ≤ pairCost ρ S T d :=
  prod_nonneg fun i _ => add_nonneg (ite_nonneg h le_rfl) (hd i)

theorem pairs_bound (A : Finset (Finset I)) (h : 0 ≤ ρ) (hd : ∀ i, 0 ≤ d i) :
    (∑ S ∈ A, ∑ T ∈ A, pairCost ρ S T d) ≤ ∏ i, (1 + ρ + 3*d i) := by
  rw [← all_pairs]
  calc
    _ ≤ ∑ S ∈ A, ∑ T : Finset I, pairCost ρ S T d :=
      sum_le_sum fun S _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun T _ _ => pair_nonneg h hd S T
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun S _ _ =>
      sum_nonneg fun T _ => pair_nonneg h hd S T

omit [DecidableEq I] in
theorem pairs_normalize (hm : 0 < μ) (h₁ : μ < 1)
    (hd : ∀ i, 0 ≤ d i) (hs : 6 * ∑ i, d i ≤ 1) :
    ((1-μ)^Fintype.card I)^2 * (∏ i, (1 + μ/(1-μ) + 3*d i)) ≤
      2 * (1-μ)^Fintype.card I := by
  have pos := sub_pos.mpr h₁
  have he : (1-μ) * (1 + μ/(1-μ)) = 1 := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ pos.ne',sub_add_cancel]
  have ht : ∀ i, (1-μ) * (1 + μ/(1-μ) + 3*d i) ≤ Real.exp (3*d i) := by
    intro i
    rw [mul_add,he,add_comm]
    exact (add_le_add (mul_le_of_le_one_left (mul_nonneg (by norm_num) (hd i))
      (sub_le_self _ hm.le)) le_rfl).trans (Real.add_one_le_exp _)
  have upper : ∏ i, Real.exp (3*d i) ≤ 2 := by
    rw [← Real.exp_sum,← mul_sum,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith only [hs,Real.log_two_gt_d9]
  have key : (1-μ)^Fintype.card I * (∏ i, (1 + μ/(1-μ) + 3*d i)) ≤ 2 := by
    have eq : (∏ _i : I, (1-μ)) = (1-μ)^Fintype.card I := by rw [prod_const,card_univ]
    rw [← eq,← prod_mul_distrib]
    refine (prod_le_prod₀ ?_ (fun i _ => ht i)).trans upper
    intro i _
    have := hd i
    positivity
  rw [sq,mul_assoc,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A second moment with input-dependent penalties -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p q : X → ℝ}
  {z D : I → X → ℝ} {μ C : ℝ}

/-- The two paths can use arbitrary shared exclusions. Only their actual
intersection has to satisfy the active-set comparison. -/
theorem score_bound {t : ℕ} (good : X → Finset I → Prop)
    (hq : Source q 0) (hc : 0 ≤ C) (hm : 0 < μ) (h₁ : μ ≤ 1/2)
    (hd : ∀ i x, 0 ≤ D i x) (hs : ∀ x, 6 * ∑ i, D i x ≤ 1)
    (square : ∀ i x, z i x ^ 2 = μ/(1-μ) + (μ/(1-μ)-1)*z i x)
    (test : ∀ S T : Finset I, S.card ≤ t → T.card ≤ t →
      covered (fun x => if good x S ∧ good x T then p x else 0) q z D (S ∪ T) C) :
    ∑ x, p x * score good z t μ x ^ 2 ≤ C * (2 * (1-μ)^Fintype.card I) := by
  let A := (univ : Finset (Finset I)).filter (fun S => S.card ≤ t)
  let ρ := μ/(1-μ)
  let r := (1-μ)^Fintype.card I
  let cost (x : X) (S T : Finset I) := pairCost ρ S T (fun i => D i x)
  let cross (S T : Finset I) (x : X) := p x * term good z S x * term good z T x
  have low : 0 ≤ ρ := div_nonneg hm.le (by linarith)
  have high : ρ ≤ 1 := (div_le_one₀ (by linarith : 0 < 1-μ)).mpr (by linarith)
  have pair (S : Finset I) (hS : S ∈ A) (T : Finset I) (hT : T ∈ A) :
      (∑ x, cross S T x) ≤ C * ∑ x, q x * cost x S T := by
    have h := (test S T (mem_filter.mp hS).2 (mem_filter.mp hT).2).pair low high square
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
    refine sum_congr rfl fun x _ => ?_
    by_cases h₁ : good x S <;> by_cases h₂ : good x T <;> simp [cross,term,h₁,h₂]
  have eq : (∑ x, p x * score good z t μ x ^ 2) =
      r^2 * ∑ S ∈ A, ∑ T ∈ A, ∑ x, cross S T x := by
    rw [sum_comm_cycle,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [score,cross,← mul_sum,← sum_mul,r,A]
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun S hS =>
    sum_le_sum (pair S hS))) (sq_nonneg r)).trans ?_
  simp only [← mul_sum]
  rw [sum_comm_cycle]
  have bound (x : X) : r^2 * (∑ S ∈ A, ∑ T ∈ A, cost x S T) ≤ 2*r :=
    (mul_le_mul_of_nonneg_left (pairs_bound A low (fun i => hd i x)) (sq_nonneg r)).trans
      (pairs_normalize hm (by linarith) (fun i => hd i x) (hs x))
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  calc
    _ ≤ ∑ x, q x * (2*r) := by
      refine sum_le_sum fun x _ => ?_
      simp only [← mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound x) (hq.1 x)
    _ = _ := by rw [← sum_mul,hq.2.1,one_mul]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing both paths on the event of distinct label sums -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ} {P Q : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)} {D : κ → X × Y → ℝ}

/-- No change of law on passing or on the distinct-sums event. -/
theorem pair_envelope (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (low : ∀ i z, ((radix k)⁻¹)^30 ≤ D i z)
    (hit : ∀ z : X × Y, Function.Injective (F z.1 + L z.2) → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → (radix k)⁻¹ ≤ D i z)
    (hP : Set.InjOn tag ↑P) (hQ : Set.InjOn tag ↑Q) :
    covered (paired p q a b F L P Q) (both p q)
      (fun i z => markCenter μ (B i) (read mul c π tag a b i z))
      D (P ∪ Q) (3 * Fintype.card (I → I)) := by
  intro H sub
  rcases H.eq_empty_or_nonempty with rfl|ne
  · have law := both_source hp hq
    have hn : 1 ≤ (Fintype.card (I → I) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (I → I) from ⟨id⟩)
    refine empty_charge law ?_ ?_ hn _ D
    · intro z
      unfold paired sectionWeight
      exact ite_nonneg (law.1 z) le_rfl
    intro z
    unfold paired sectionWeight
    split
    · exact le_rfl
    exact law.1 z
  obtain ⟨G,path,inc,half⟩ := half_path sub
  rcases path with path|path
  · exact chain hc onto he room wide hk hd hμ hm rate hb hp hq low hit hP hQ ne sub path inc half
  have eq : paired p q a b F L P Q = paired p q a b F L Q P := by
    have symm {Z : Type} [Fintype Z] (t : Z → Finset κ → κ → Prop) :
        crossing t P Q = crossing t Q P := by
      ext z
      simp [crossing,and_comm]
    unfold paired
    rw [symm,symm (cellChecks q b)]
  rw [eq]
  exact chain hc onto he room wide hk hd hμ hm rate hb hp hq low hit hQ hP ne
    (sub.trans (union_comm P Q).subset) path inc half

/-- The path meets the size condition, has distinct tags and passes both marginal scans. -/
@[expose] def admissible (p : X → ℝ) (q : Y → ℝ) (a : X → κ → Site e f l)
    (b : Y → κ → Site e f l) (tag : κ → Word (e/2)) (short : Finset κ → Prop)
    (z : X × Y) (P : Finset κ) :=
  short P ∧ Set.InjOn tag ↑P ∧ traceOK (cellChecks p a) z.1 P ∧ traceOK (cellChecks q b) z.2 P

/-- Product weights restricted to pairs whose coordinatewise sums are all distinct. -/
@[expose] def distinctLaw (p : X → ℝ) (q : Y → ℝ) (F : X → I → A) (L : Y → I → A)
    (z : X × Y) :=
  if Function.Injective (F z.1 + L z.2) then both p q z else 0

end PolylogExtractors.Mosaic.Joint

end

/-! ## The repeated-row estimate for fixed shifts -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)} {D : κ → X × Y → ℝ}

/-- Centered expansion over admissible cell paths with bins and input weights fixed. -/
@[expose] def fixedScore (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (π : Word f →ₗ[ZMod 2] Word d)
    (p : X → ℝ) (q : Y → ℝ) (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (tag : κ → Word (e/2)) (B : κ → Finset (Word d)) (short : Finset κ → Prop)
    (μ : ℝ) :=
  score (admissible p q a b tag short)
    (fun i z => markCenter μ (B i) (read mul c π tag a b i z)) (Fintype.card κ) μ

theorem fixed_bound (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (low : ∀ i z, ((radix k)⁻¹)^30 ≤ D i z)
    (hit : ∀ z : X × Y, Function.Injective (F z.1 + L z.2) → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → (radix k)⁻¹ ≤ D i z)
    (small : ∀ z, 6 * ∑ i, D i z ≤ 1) (short : Finset κ → Prop) :
    ∑ z, distinctLaw p q F L z * fixedScore mul c π p q a b tag B short μ z ^ 2 ≤
      3 * Fintype.card (I → I) * (2 * (1-μ)^Fintype.card κ) := by
  have law := both_source hp hq
  have ha := zero_lt_two.trans_le (radix_large hk)
  have hd' (i : κ) (z : X × Y) := (by positivity : 0 ≤ ((radix k)⁻¹)^30).trans (low i z)
  refine score_bound _ law (by positivity) hμ hm hd' small
    (fun i z => markCenter_square_affine (by linarith) _ _) ?_
  intro P Q _ _
  by_cases h : (short P ∧ Set.InjOn tag ↑P) ∧ (short Q ∧ Set.InjOn tag ↑Q)
  · have eq : (fun z => if admissible p q a b tag short z P ∧
        admissible p q a b tag short z Q then distinctLaw p q F L z else 0) =
        paired p q a b F L P Q := by
      funext z
      simp only [admissible,h.1.1,h.1.2,h.2.1,h.2.2,true_and,distinctLaw,both,paired,
        sectionWeight,crossing,mem_filter,mem_univ,ite_and]
      split_ifs <;> rfl
    rw [eq]
    exact pair_envelope hc onto he room wide hk hd hμ hm rate hb hp hq low hit h.1.2 h.2.2
  have never (z : X × Y) : ¬ (admissible p q a b tag short z P ∧
      admissible p q a b tag short z Q) :=
    fun h' => h ⟨⟨h'.1.1,h'.1.2.1⟩,⟨h'.2.1,h'.2.2.1⟩⟩
  intro U _
  simp only [never,↓reduceIte,zero_mul,sum_const_zero,abs_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun z _ =>
    mul_nonneg (law.1 z) (prod_nonneg fun i _ => hd' i z))

end PolylogExtractors.Mosaic.Joint

end

/-! ## The score integrated over the two retained bundle vectors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower
local notation "𝔽" => ZMod 2

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] {j e f l d n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d} {μ : ℝ} {P : FoldLayout j e f l}
  {tag : GridIndex (deg j) ↪ Word (e/2)}
  {word : R → I} {row : R → Cuts.State (deg j)}

/-- Lexicographic cell index with columns numbered by `deg j` bits. -/
abbrev BoardCell (R : Type) (j : ℕ) := Cell R (Cuts.State (deg j))
/-- Cell acceptance sets determined by the two families of panel labels. -/
abbrev Bins (R : Type) (j e f l d : ℕ) :=
  (R → Panel j e f l) → (R → Panel j e f l) → BoardCell R j → Finset (Word d)

/-- Evaluate the cell expansion after fixing both panels and their induced bins. -/
@[expose] def rowScore (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (π : Word f →ₗ[𝔽] Word d)
    (P : FoldLayout j e f l) (tag : GridIndex (deg j) ↪ Word (e/2))
    (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (B : Bins R j e f l d) (short : Finset (BoardCell R j) → Prop) (μ : ℝ)
    (x : X) (y : Y) :=
  let u := panelView P word row F
  let v := panelView P word row L
  fixedScore mul c π (freeze p u (u x)) (freeze q v (v y)) (cellView P word F)
    (cellView P word L) (cellTag tag row) (B (u x) (v y)) short μ (x,y)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Mass of the passing samples when every bin misses -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J X Y A : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
  {μ : ℝ} {S U : Finset I} {a : ℕ}

theorem passing (hμ : 0 ≤ μ) (hm : μ < 1) (sub : U ⊆ S)
    (t : Run I J X) (u : Run I J Y) (x : X) (y : Y)
    (tag : Lex (U × J) → A)
    (sep : ∀ i j, tag i = tag j → (ofLex i).2 = (ofLex j).2)
    (z : Lex (U × J) → X × Y → ℝ) (miss : ∀ i, z i (x,y) = μ / (1-μ))
    (D : X × Y → Finset (Lex (U × J)) → Prop)
    (ok : ∀ T : Finset (Lex (U × J)), Set.InjOn tag ↑T → traceOK
      (t U) x T → traceOK (u U) y T → D (x,y) T) :
    prob (tensor (pathWeight μ)) (fun ω => nice S a ω ∧
      ∀ i ∈ U, ¬ dropRow (scan t x) (scan u y) (20*a) U i ω) ≤
    score D z (Fintype.card (Lex (U × J))) μ (x,y) := by
  let E (T : Finset (Lex (U × J))) := T.card ≤ Fintype.card (Lex (U × J)) ∧ D (x,y) T
  let law := coin_source J hμ hm.le
  rw [score_eq_path_mass hm miss]
  refine le_trans (b := prob (pathWeight μ) E) ?_ (le_of_eq ?_)
  swap
  · refine sum_congr rfl fun T _ => ?_
    simp only [E,card_le_univ,true_and]
  rw [← join_prob E,← restrict_tensor law U (fun ω => E (join ω))]
  refine prob_mono (tensor_source I law) ?_
  rintro ω ⟨good,pass⟩
  refine ⟨card_le_univ _,ok _ (nice_inj sub good tag sep) (scan_trace ?_) (scan_trace ?_)⟩
  · exact fun i hi bad => pass i hi ⟨good.1 i (sub hi),Or.inl bad⟩
  exact fun i hi bad => pass i hi ⟨good.1 i (sub hi),Or.inr bad⟩

end PolylogExtractors.Mosaic.Joint

end
