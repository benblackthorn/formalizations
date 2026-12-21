module

public import PEMultiPickRegime

public section
noncomputable section

/-! # The score attached to any retained subset of a labelled grid -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset R}

@[expose] def outcome (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (U : Finset R) :=
  rowScore M.mul M.coeff M.window P M.tag (inside word U) (inside row U) F L p q
    (bins M s row U) (fun _ => True) (hitRate (deg j) s)

@[expose] def blank (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (S : Finset R) (x : X) (y : Y) :=
  ∀ i ∈ S, (M.readout (fineHit (deg j) s) P.labels P.labels).count
      (F x (word i)) (L y (word i)) (row i) = 0

theorem Regime.retain (r : Regime P M n s)
    {word : R → I} {row : R → Cuts.State (deg j)}
    {F : X → I → Word n} {L : Y → I → Word n} {x : X} {y : Y}
    (small : S.card ≤ n^8) (hg : 2 + (10*scale n)*S.card ≤ lostBits (deg j)*m)
    (miss : blank P M s word row F L S x y)
    (left : ¬ poorSample P p F word row S m x) (right : ¬ poorSample P q L word row S m y) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, outcome P M s word row F L p q U x y ^ 2 :=
  Joint.retain r.hk r.spec.pos r.spec.small r.spec.upper small hg
    (shifted_miss P M word row F L miss) left right

end PolylogExtractors.Mosaic.Joint

end

/-! ## Keeping the sum of the cell penalties small -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X : Type} [Fintype I] {k n : ℕ}

@[expose] def penalty (k : ℕ) (rare : I → X → Prop) (i : I) (x : X) : ℝ :=
  if rare i x then (radix k)⁻¹ else ((radix k)⁻¹)^30

omit [Fintype I] in
theorem penalty_low (hk : IndexRange n k) (rare : I → X → Prop) (i : I) (x : X) :
    ((radix k)⁻¹)^30 ≤ penalty k rare i x := by
  have ha := one_le_two.trans (radix_large hk)
  have pos := zero_lt_one.trans_le ha
  unfold penalty
  split
  · exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha)
      (by decide : 1 ≤ 30)).trans_eq (pow_one _)
  exact le_rfl

theorem radix_room (hk : IndexRange n k) : (2:ℝ)^k ≤ radix k ^ 29 := by
  have width := hk.width
  rw [radix,← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem penalty_small (hk : IndexRange n k) (rare : I → X → Prop)
    (hc : Fintype.card I ≤ n^10 * 2^k)
    (hs : ∀ x, (univ.filter fun i => rare i x).card ≤ n^19)
    (x : X) : 6 * ∑ i, penalty k rare i x ≤ 1 := by
  have ha := one_le_two.trans (radix_large hk)
  have pos := zero_lt_one.trans_le ha
  have size := hk.large
  have s₁ : 12 * (Fintype.card I : ℝ) ≤ radix k ^ 30 := by
    have h : 12 * Fintype.card I ≤ n^20 * 2^k := by
      apply (Nat.mul_le_mul_left 12 hc).trans
      rw [← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      exact (Nat.mul_le_mul_right _ (by omega : 12 ≤ n)).trans
        ((pow_succ' n 10).symm.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
    have u : 12 * (Fintype.card I : ℝ) ≤ (n:ℝ)^20 * 2^k := by exact_mod_cast h
    rw [pow_succ']
    exact u.trans (mul_le_mul (radix_size hk) (radix_room hk) (by positivity) pos.le)
  have s₂ : 12 * ((univ.filter fun i => rare i x).card : ℝ) ≤ radix k := by
    have h : 12 * (univ.filter fun i => rare i x).card ≤ n^20 :=
      (Nat.mul_le_mul (by omega : 12 ≤ n) (hs x)).trans_eq (pow_succ' n 19).symm
    exact le_trans (by exact_mod_cast h) (radix_size hk)
  have bound : ∑ i, penalty k rare i x ≤
      ∑ i, ((if rare i x then (radix k)⁻¹ else 0) + ((radix k)⁻¹)^30) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : rare i x <;> simp [penalty,h]
    positivity
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv] at bound
  have h₁ := (div_le_div_iff₀ (by positivity : 0 < radix k ^ 30) (by norm_num : (0:ℝ) < 12)).mpr
    (by rw [mul_comm,one_mul]; exact s₁ : (Fintype.card I : ℝ) * 12 ≤ 1 * radix k ^ 30)
  have h₂ := (div_le_div_iff₀ pos (by norm_num : (0:ℝ) < 12)).mpr
    (by rw [mul_comm,one_mul]; exact s₂ :
      ((univ.filter fun i => rare i x).card : ℝ) * 12 ≤ 1 * radix k)
  linarith only [bound,h₁,h₂]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Decay on the complement and on a prescribed list -/

section

namespace PolylogExtractors.Mosaic

variable {n a s r N : ℕ} {μ π : ℝ}

theorem Calibration.outside_decay (h : Calibration a s μ π) (cap : 2^a ≤ 2*N) :
    8*(1-π)^N + 1/(2:ℝ)^(10*s) ≤ 9/2^(10*s) := by
  have size : ((10*s:ℕ):ℝ) ≤ (N:ℝ)*π := by
    have x : (2:ℝ)^a ≤ 2*N := by exact_mod_cast cap
    have y := mul_le_mul_of_nonneg_right x h.positive.le
    push_cast
    linarith only [y,h.first,Nat.cast_nonneg (α := ℝ) s]
  have tiny : (1-π)^N ≤ 1/(2:ℝ)^(10*s) := by
    have step : 1-π ≤ Real.exp (-π) := by
      rw [sub_eq_add_neg,add_comm]
      exact Real.add_one_le_exp _
    apply (pow_le_pow_left₀ (sub_nonneg.mpr (h.half.trans (by norm_num))) step N).trans
    rw [← Real.exp_natCast_mul,mul_neg,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(10*s))
    apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (10*s)).trans
    rwa [← Real.exp_natCast_mul,mul_one,Real.exp_le_exp]
  simp only [div_eq_mul_inv] at tiny ⊢
  linarith only [tiny]

theorem outside_sum (hs : 1 ≤ s) (eq : r*a = s) :
    ((2^a:ℕ).choose r : ℝ)*(9/2^(10*s)) ≤ 1/(2:ℝ)^s := by
  have count : ((2^a:ℕ).choose r : ℝ) ≤ 2^s := by
    exact_mod_cast (Nat.choose_le_pow (2^a) r).trans_eq
      (by rw [← pow_mul,mul_comm a,eq])
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 9/(2:ℝ)^(10*s))).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm]
  apply (mul_le_mul_of_nonneg_left (by norm_num : (9:ℝ) ≤ 2^4) (by positivity)).trans
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end PolylogExtractors.Mosaic

end

/-! ## Counting retained sets without charging for a choice of larger batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {J : Type} [Fintype J] {π : ℝ} {h Q : ℕ}

/-- Multiply each selected position by 256 before summing over the entire cube. -/
theorem retained_sum (hπ : 0 ≤ π) (hmean : Fintype.card J * π ≤ 400*h) (Q : ℕ) :
    ∑ S ∈ (univ : Finset (Finset J)).filter (fun S => Q ≤ 2*S.card), π^S.card ≤
      (2:ℝ)^(204800*h) / 2^(4*Q) := by
  have large : (1 + 256*π)^Fintype.card J ≤ (2:ℝ)^(204800*h) := by
    have a : 1 + 256*π ≤ Real.exp (256*π) :=
      (add_comm ..).trans_le (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (by positivity) a _).trans ?_
    rw [← Real.exp_natCast_mul,← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    have b := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (204800*h))
    push_cast at b ⊢
    linarith only [b,hmean,Nat.cast_nonneg (α := ℝ) h]
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ large
  have prod : (1 + 256*π)^Fintype.card J =
      ∑ S : Finset J, (256*π)^S.card := by
    have eq := prod_add_one (f := fun _ => (256:ℝ)*π) (univ : Finset J)
    rw [add_comm (1:ℝ)]
    simpa only [prod_const,card_univ,powerset_univ] using eq
  rw [prod]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun _ _ _ => by positivity))
  intro S hs
  have hq := (mem_filter.mp hs).2
  rw [mul_pow,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem retained_small (hπ : 0 ≤ π) (hmean : Fintype.card J * π ≤ 400*h)
    (hq : 204801*h+2 ≤ Q) :
    4 * (2:ℝ)^Q * (2:ℝ)^h *
      (∑ S ∈ (univ : Finset (Finset J)).filter (fun S => Q ≤ 2*S.card), π^S.card)
      ≤ 1/(2:ℝ)^(2*Q) := by
  refine (mul_le_mul_of_nonneg_left (retained_sum hπ hmean Q) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end PolylogExtractors.Mosaic.Joint

end

/-! ## The exceptional event controlled by the retained scores -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]

@[expose] def retained (J : Type) [Fintype J] (Q : ℕ) :=
  (univ : Finset (Finset J)).filter fun U => Q ≤ 2*U.card ∧ U.card ≤ Q

@[expose] def rescue (W : Finset J → X → Y → ℝ) (Q : ℕ) (x : X) (y : Y) :=
  1/4 ≤ (2:ℝ)^Q * ∑ U ∈ retained J Q, W U x y ^ 2

omit [Fintype X] [Fintype Y] in
theorem rescue_subset (W : Finset J → X → Y → ℝ) (x : X) (y : Y)
    {S : Finset J} {Q : ℕ} (hc : S.card = Q)
    (bound : 1/4 ≤ (2:ℝ)^Q * ∑ U ∈ S.powerset.filter (fun U => Q ≤ 2*U.card),
      W U x y ^ 2) : rescue W Q x y := by
  refine bound.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (by positivity))
  intro U hU
  obtain ⟨hs,hu⟩ := mem_filter.mp hU
  exact mem_filter.mpr ⟨mem_univ _,hu,(card_le_card (mem_powerset.mp hs)).trans_eq hc⟩

variable {p : X → ℝ} {q : Y → ℝ} {Δ : X → Y → Prop} {π : ℝ} {Q h : ℕ}

@[expose] def energy (p : X → ℝ) (q : Y → ℝ) (Δ : X → Y → Prop) (W : X → Y → ℝ) :=
  ∑ x, p x * ∑ y, q y * (if Δ x y then W x y ^ 2 else 0)

/-- Bound the event probability by four times the scaled sum of energies. -/
theorem chance_le_energy {I : Type} {E : X → Y → Prop}
    (hp : Source p 0) (hq : Source q 0) (A : Finset I) (W : I → X → Y → ℝ)
    (force : ∀ x y, Δ x y → E x y → 1/4 ≤ (2:ℝ)^Q * ∑ i ∈ A, W i x y ^ 2) :
    chance p q (fun x y => Δ x y ∧ E x y) ≤
      4 * (2:ℝ)^Q * ∑ i ∈ A, energy p q Δ (W i) := by
  unfold chance energy
  rw [sum_comm (s := A),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,mul_left_comm,sum_comm (s := A)]
  apply mul_le_mul_of_nonneg_left _ (hp.1 x)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  by_cases hd : Δ x y
  · simp only [hd,ite_true,true_and]
    split
    · next he =>
        rw [mul_assoc]
        exact (show (1:ℝ) ≤ 4*(1/4) by norm_num).trans
          (mul_le_mul_of_nonneg_left (force x y hd he) (by norm_num))
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  simp [hd]

theorem rescue_bound (hp : Source p 0) (hq : Source q 0) (W : Finset J → X → Y → ℝ)
    (hπ : 0 ≤ π) (hmean : Fintype.card J * π ≤ 400*h) (hQ : 204801*h+2 ≤ Q)
    (moment : ∀ U : Finset J, U.card ≤ Q → energy p q Δ (W U) ≤ (2:ℝ)^h * π^U.card) :
    chance p q (fun x y => Δ x y ∧ rescue W Q x y) ≤ 1/(2:ℝ)^(2*Q) := by
  let A := retained J Q
  have total : ∑ U ∈ A, energy p q Δ (W U) ≤
      (2:ℝ)^h * (∑ U ∈ (univ : Finset (Finset J)).filter fun U => Q ≤ 2*U.card, π^U.card) := by
    rw [mul_sum]
    refine (sum_le_sum (fun U hU => moment U (mem_filter.mp hU).2.2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      (fun U hU => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU).2.1⟩)
      (fun _ _ _ => by positivity)
  apply le_trans _ (retained_small hπ hmean hQ)
  rw [mul_assoc (4 * (2:ℝ)^Q)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total (by positivity))
  exact chance_le_energy (Q := Q) (E := rescue W Q) hp hq A W (fun _ _ _ h => h)

end PolylogExtractors.Mosaic.Joint

end

/-! ## The repeated-row energy on a rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)}

theorem moment (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (size : Fintype.card κ ≤ n^10 * 2^k)
    (collisions : ∀ x y, Function.Injective (F x + L y) →
      (univ.filter (conflicts tag (fun i => (a x i).1 + (b y i).1))).card ≤ n^19)
    (short : Finset κ → Prop) :
    energy p q (fun x y => Function.Injective (F x + L y))
      (fun x y => fixedScore mul c π p q a b tag B short μ (x,y)) ≤
      3 * Fintype.card (I → I) * (2 * (1-μ)^Fintype.card κ) := by
  let rare (i : κ) (z : X × Y) := Function.Injective (F z.1 + L z.2) ∧
    conflicts tag (fun j => (a z.1 j).1 + (b z.2 j).1) i
  have hs (z : X × Y) : (@filter κ
    (fun i => rare i z) (fun _ => propDecidable _) univ).card ≤ n^19 := by
    by_cases h : Function.Injective (F z.1 + L z.2)
    · simpa only [rare,h,true_and] using collisions z.1 z.2 h
    simp [rare,h]
  have hit (z : X × Y) (hz : Function.Injective (F z.1 + L z.2)) (i j : κ)
      (ne : i ≠ j) (eq : tag i = tag j)
      (h : (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1) :
      (radix k)⁻¹ ≤ penalty k rare i z :=
    (ite_eq_left (show rare i z from ⟨hz,j,ne,eq,h⟩)).symm.le
  have H := fixed_bound hc onto he room wide hk hd hμ hm rate hb hp hq
    (penalty_low hk rare) hit (penalty_small hk rare size hs) short
  refine le_trans (le_of_eq ?_) H
  rw [Fintype.sum_prod_type]
  unfold energy
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Function.Injective (F x + L y) <;> simp [distinctLaw,both,h,mul_assoc]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Averaging a fixed-transcript energy estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y A B : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

theorem average_twice (hp : Source p 0) (hq : Source q 0) (u : X → A) (v : Y → B)
    (G : A → B → X → Y → ℝ) (δ : ℝ)
    (bound : ∀ a b, ∑ x, freeze p u a x * ∑ y, freeze q v b y * G a b x y ≤ δ) :
    ∑ x, p x * ∑ y, q y * G (u x) (v y) x y ≤ δ := by
  let T (a : A) (x : X) := ∑ y, q y * G a (v y) x y
  change ∑ x, p x * T (u x) x ≤ δ
  rw [freeze_average hp u T]
  have inner (a : A) : ∑ x, freeze p u a x * T a x ≤ δ := by
    have eq (x : X) : T a x =
        ∑ y, q y * ∑ y', freeze q v (v y) y' * G a (v y) x y' :=
      freeze_average hq v (fun b y' => G a b x y')
    simp_rw [eq]
    have swap (x : X) : freeze p u a x * (∑ y, q y * ∑ y', freeze q v (v y) y' * G a (v y) x y') =
        ∑ y, q y * (freeze p u a x * ∑ y', freeze q v (v y) y' * G a (v y) x y') := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _
    simp only [swap]
    rw [sum_comm]
    refine le_trans ?_ (le_of_eq (by rw [← sum_mul,hq.2.1,one_mul] :
      (∑ y, q y * δ) = δ))
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (bound a (v y)) (hq.1 y)
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (inner _) (hp.1 x)).trans_eq
    (by rw [← sum_mul,hp.2.1,one_mul])

theorem energy_average (hp : Source p 0) (hq : Source q 0) (u : X → A) (v : Y → B)
    (Δ : X → Y → Prop) (W : A → B → X → Y → ℝ) (δ : ℝ)
    (bound : ∀ a b, energy (freeze p u a) (freeze q v b) Δ (W a b) ≤ δ) :
    energy p q Δ (fun x y => W (u x) (v y) x y) ≤ δ :=
  average_twice hp hq u v (fun a b x y => if Δ x y then W a b x y ^ 2 else 0) δ bound

end PolylogExtractors.Mosaic.Joint

end
