module

public import PEMatchedDrift

public section
noncomputable section

/-! # Equality from the correlations of matching characters -/

section

namespace PolylogExtractors.MultiShift
open Finset

open Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {m : ℕ}

theorem collision (X Y : Ω → Word m) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ a, a ≠ 0 → |avg (fun x => phase a (X x) * phase a (Y x))| ≤ δ) :
    avg (fun x => if X x = Y x then (1:ℝ) else 0) ≤ 1/2^m + δ := by
  have h0 (x : Ω) : (if X x = Y x then (1:ℝ) else 0) =
      avg (fun a => phase a (X x)*phase a (Y x)) := by
    rw [avg, Fourier.orth, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp only [h0]
  rw [Avg.interchange, ← TV.card_real m]
  apply one_exception 0 hd
  · apply Avg.le
    intro x
    apply (le_abs_self _).trans
    simp only [abs_mul, Fourier.abs_phase, mul_one, le_refl]
  exact fun a ha => (le_abs_self _).trans (h a ha)

theorem atom_zero (X : Ω → Word m) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ a, a ≠ 0 → |avg (fun x => phase a (X x))| ≤ δ) :
    avg (fun x => if X x = 0 then (1:ℝ) else 0) ≤ 1/2^m + δ := by
  apply collision X (fun _ => 0) hd
  intro a ha
  have e : phase a 0 = 1 := by simp [phase, sign]
  simp only [e, mul_one]
  exact h a ha

end PolylogExtractors.MultiShift

end

/-! ## Vanishing of a specified complete block of the random direction -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

open Classical

theorem uniform_window {D w s : ℕ} (h : s+w ≤ D) (g : Word w → ℝ) :
    avg (fun x : Word D => g (window w s x)) = avg g :=
  (resample h (fun _ => g) (fun _ _ _ => rfl)).trans (Avg.const _)

namespace Plan

theorem direction_zero {p : Plan} {m j : ℕ} (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    (hj : (j+1)*p.L ≤ m) :
    avg (fun a => if p.decode (window p.L (j*p.L) (p.direction m a)) = 0 then
      (1:ℝ) else 0) ≤ 1/2^p.L + 1/2^(200*p.A) := by
  let X (r : Word (p.v+p.v)) := window p.L (j*p.L) (shift p.vIndex (p.padded m) r)
  have h : avg (fun r => if X r = 0 then (1:ℝ) else 0) ≤ 1/2^p.L + 1/2^(200*p.A) := by
    apply atom_zero _ (by positivity)
    intro a ha
    obtain ⟨b,hb,he⟩ := pull_phase _ (p.direction_zero_block hj)
      (fun x y => Window.add x y _ _) ha
    simp only [X, he]
    exact direction_bias hm hL hb
  have he (y : Word p.L) : p.decode y = 0 ↔ y = 0 := p.decode.map_eq_zero_iff
  simp only [he]
  exact (uniform_window (D := p.addr) (w := p.v+p.v) (s := 0)
    (by rw [Nat.zero_add]; exact p.addr_low)
    (fun r => if X r = 0 then (1:ℝ) else 0)).le.trans h

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Uniform offset differences for distinct field values, nonzero initial window and `2qL ≤ m` -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

variable {p : MultiShift.Plan} {a : Word p.addr} {i k : Suffix p}

theorem scale_avg {E : Type} [Field E] [Fintype E] {α : E} (hα : α ≠ 0)
    (β : E) (f : E → ℝ) : avg (fun x => f (α*x+β)) = avg f := by
  have hs : Function.Surjective (fun x : E => α*x) := by
    intro y
    exact ⟨y/α,mul_div_cancel₀ _ hα⟩
  exact (push_uniform (fun x z => mul_add α x z) hs (fun u => f (u+β))).trans
    (Avg.reindex (Equiv.addRight β) f)

theorem shift_avg (h : q*p.L+q*p.L ≤ m)
    (hn : window (q*p.L) 0 (p.direction m a) ≠ 0) (hi : p.alpha a i ≠ p.alpha a k)
    (f : K p.J → ℝ) :
    avg (fun c : Word m => f (shift p q m a (drift p q a c) i -
      shift p q m a (drift p q a c) k)) = avg f := by
  have ha (x y : Word m) : drift p q a (x+y) = drift p q a x + drift p q a y := by
    rw [drift,against,ends_add,polar_add]
    rfl
  refine (push_uniform ha (drift_onto p h a hn)
    (fun x => f (shift p q m a x i - shift p q m a x k))).trans ?_
  let β := (p.alpha a i ^ 2 - p.alpha a k ^ 2) * base p q (p.direction m a)
  refine Eq.trans (Avg.cong ?_) (scale_avg (sub_ne_zero.mpr hi) β f)
  intro x
  apply congrArg f
  unfold β shift
  ring

theorem shift_match (h : q*p.L+q*p.L ≤ m)
    (hn : window (q*p.L) 0 (p.direction m a) ≠ 0) (hi : p.alpha a i ≠ p.alpha a k)
    (hj : j < p.t) :
    avg (fun c : Word m => if p.zCoord j (shift p q m a (drift p q a c) i) =
      p.zCoord j (shift p q m a (drift p q a c) k) then (1:ℝ) else 0) = 1/2^(p.e j) := by
  let L := AddMonoidHom.mk' (p.zCoord j) (p.zCoord_add j)
  let g (y : K (p.eIndex j)) : ℝ := if y = 0 then 1 else 0
  have eq (x y : K p.J) : g (L (x-y)) = if p.zCoord j x = p.zCoord j y then 1 else 0 := by
    simp only [g,map_sub,sub_eq_zero]
    rfl
  have H := shift_avg h hn hi (fun x => g (L x))
  simp only [eq] at H
  refine H.trans ((push_uniform (p.zCoord_add j) (p.zCoord_onto hj) g).trans ?_)
  simp [avg,g,Tower.card,MultiShift.Plan.e]

end PolylogExtractors.Matched

end

/-! ## Product tests under independent additive displacements -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {D m : ℕ} {ι : Type} {S : Finset ι} {X : Word D → ι → Word m}

/-- Translate one output in `S` arbitrarily while preserving the others in `S`. -/
theorem separable_good (linear : ∀ x z i, X (x+z) i = X x i + X z i)
    (move : ∀ i ∈ S, ∀ y, ∃ z, X z i = y ∧ ∀ k ∈ S, k ≠ i → X z k = 0) :
    Good S X 0 := by
  classical
  intro f _
  suffices avg (fun x => ∏ i ∈ S, f i (X x i)) = ∏ i ∈ S, avg (f i) by
    rw [this, sub_self, abs_zero]
  induction S using Finset.induction_on with
  | empty => simp [Avg.const]
  | @insert i S hi ih =>
    have hs : S ⊆ insert i S := subset_insert i S
    have ih' := ih fun k hk y => by
      obtain ⟨z,hz,hd⟩ := move k (hs hk) y
      exact ⟨z,hz,fun j hj => hd j (hs hj)⟩
    simp only [prod_insert hi]
    let G (x : Word D) := ∏ k ∈ S, f k (X x k)
    let F (x : Word D) (y : Word m) := f i (X x i + y) * G x
    have H (y : Word m) : avg (fun x => F x y) =
        avg (fun x => f i (X x i) * G x) := by
      obtain ⟨z,hz,hd⟩ := move i (mem_insert_self _ _) y
      rw [← translate (fun x => f i (X x i) * G x) z]
      refine Avg.cong fun x => ?_
      have h : G (x+z) = G x := by
        refine prod_congr rfl fun k hk => ?_
        rw [linear, hd k (hs hk) (by rintro rfl; exact hi hk), add_zero]
      rw [h, linear, hz]
    have e := Avg.interchange (fun y x => F x y)
    simp only [H, Avg.const] at e
    change avg (fun x => f i (X x i) * G x) = avg (f i) * ∏ k ∈ S, avg (f k)
    rw [e]
    have hu (x : Word D) : avg (F x) = avg (f i) * G x := by
      unfold F
      rw [Avg.mulc]
      exact congrArg (· * G x) (Avg.reindex (Equiv.addLeft (X x i)) (f i))
    simp only [hu, Avg.cmul]
    exact congrArg (avg (f i) * ·) ih'

end PolylogExtractors.MultiShift

end

/-! ## Extending a list of keys to the full interpolation arity -/

section

namespace PolylogExtractors.MultiShift
open Finset

theorem prescribe_keys {A Y Z : Type} [Fintype A] {h : ℕ}
    {F : A → Z → Y} (H : Shift.Interpolates h F)
    (S : Finset A) (hs : S.card ≤ h+1) (ha : h+1 ≤ Fintype.card A) (f : A → Y) :
    ∃ z, ∀ i ∈ S, F i z = f i := by
  classical
  obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by simpa using ha : h+1 ≤ (univ : Finset A).card)
  let e := (Finset.equivFinOfCardEq hc).symm
  let key (i : Fin (h+1)) := (e i).val
  obtain ⟨z,hz⟩ := H key (Subtype.val_injective.comp e.injective) (f ∘ key)
  refine ⟨z, fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,ht hi⟩
  have he : key j = i := congrArg Subtype.val hj
  rw [← he]
  exact congrFun hz j

theorem interpolated_good {ι : Type} {d h n w : ℕ} {S : Finset ι}
    {key : ι → Word d} {F : Word d → Word n → Word w}
    (H : Shift.Interpolates h F) (Hadd : ∀ a u v, F a (u+v) = F a u + F a v)
    (hk : Set.InjOn key S) (hs : S.card ≤ h+1) (ha : h+1 ≤ 2^d) :
    Good S (fun z i => F (key i) z) 0 := by
  classical
  refine separable_good (fun x y i => Hadd _ _ _) ?_
  intro i hi y
  obtain ⟨z,hz⟩ := prescribe_keys H (S.image key) (card_image_le.trans hs)
    (by simpa [Word, ZMod.card] using ha) (fun k => if k = key i then y else 0)
  refine ⟨z, ?_, ?_⟩
  · exact (hz _ (mem_image_of_mem _ hi)).trans (ite_eq_left rfl)
  · intro a hA hne
    exact (hz _ (mem_image_of_mem _ hA)).trans
      (ite_eq_right (fun he => hne (hk hA hi he)))

end PolylogExtractors.MultiShift

end

/-! ## Closing the recurrence for all scales -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem err_step {j s : ℕ} (hs : s ≤ arity j) :
    1/2^(200*p.A) + 2^s * (2^s * (p.err j + p.eta j^(2^j))) ≤ p.err (j+1) := by
  have he := (p.err_pos j).le
  have hη := (p.eta_power j).trans (p.err_lo j)
  have hr := (Vary.cheaper (show 64*p.A ≤ 200*p.A by omega)).trans (p.err_lo j)
  have h1 : 1/2^(200*p.A) ≤ (2:ℝ)^(s+s+1) * p.err j :=
    hr.trans (le_mul_of_one_le_left he (one_le_pow₀ (by norm_num)))
  have h2 : (2:ℝ)^s * (2^s * (p.err j + p.eta j^(2^j))) ≤ 2^(s+s+1) * p.err j := by
    rw [pow_succ, pow_add, mul_assoc (_^s * _^s), ← mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hη _) (by positivity)
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul, ← mul_assoc, ← pow_succ', err, err, ← mul_div_assoc, ← pow_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [arity_double] at hs
  rw [pow_succ]
  have : 0 < (2:ℕ)^j := by positivity
  omega

theorem shift_at {m : ℕ} (hm : m ≤ 2^32*p.M) (j : ℕ) (a : Word m) (ha : a ≠ 0) :
    |avg (fun z => phase a (shift (p.sIndex j) m z))| ≤ p.eta j := by
  apply (shift_bias _ ha).trans
  rw [eta, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : m ≤ 2^(32 + Nat.clog 2 (2*p.M)) := by
    rw [pow_add]
    exact hm.trans (Nat.mul_le_mul_left _ ((by omega : p.M ≤ 2*p.M).trans
      (Nat.le_pow_clog (by decide) _)))
  have h' : m * 2^p.precision j ≤ 2^deg (p.sIndex j) := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (le_trans (by omega)
      (large (p.precision j + 40 + Nat.clog 2 (2*p.M))))
  exact_mod_cast h'

end Plan

end PolylogExtractors.MultiShift

end

/-! ## The centered part of a product of convolutions -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {Ω ι Z : Type} [Fintype Ω] [Fintype Z] [Nonempty Z] {m l : ℕ}
  {ε δ : ℝ} {S : Finset ι} {X : Ω → ι → Word m}

theorem drift_single (Y : Z → Word m) (hY : ∀ a : Word m, a ≠ 0 →
    |avg (fun z => phase a (Y z))| ≤ δ)
    (hd : 0 ≤ δ) {f : Word m → ℝ} (hf : Weight f) :
    avg (fun x => |drift Y f x|) ≤ δ := by
  have h := drift_abs_avg (fun _ : Unit => Y) (δ := δ) (fun a ha => by
    rw [Avg.const]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hY a ha) 2) hd hf
  rwa [Avg.const] at h

theorem drift_product (hS : S.Nonempty) (hd : 0 ≤ δ)
    (h : ∀ U ⊆ S, U.card ≤ l → Good U X ε)
    (Y : Z → Word m) (hY : ∀ a : Word m, a ≠ 0 → |avg (fun z => phase a (Y z))| ≤ δ)
    {f : ι → Word m → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun x => ∏ i ∈ S, drift Y (f i) (X x i))| ≤ 2^S.card * (ε + δ^l) := by
  let r (i : ι) (u : Word m) := drift Y (f i) u / 2
  have hr (i : ι) : Weight (r i) := by
    intro x
    unfold r
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_one (by norm_num)).mpr (drift_abs _ (hf i) _)
  have hz (i : ι) : avg (r i) = 0 := by
    unfold r
    rw [Avg.div, drift_zero, zero_div]
  have ha (i : ι) : avg (fun x => |r i x|) ≤ δ := by
    simp only [r, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), Avg.div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((drift_single Y hY hd (hf i)).trans (by linarith))
  have H := centered_product hS hd h hr hz ha
  simp only [r, prod_div_distrib, prod_const, Avg.div, abs_div,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)] at H
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp H

end PolylogExtractors.MultiShift

end

/-! ## Dyadic amplification by one more scale -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {Ω ι Z : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] {m l : ℕ}
  {ε δ : ℝ} {S : Finset ι} {X : Ω → ι → Word m}

/-- The preceding comparison on all subsets of at most l indices controls the
new one after convolution. The estimate is applied when S has at most 2l indices. -/
theorem convolve (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (h : ∀ U ⊆ S, U.card ≤ l → Good U X ε)
    (Y : Z → Word m) (hY : ∀ a : Word m, a ≠ 0 → |avg (fun z => phase a (Y z))| ≤ δ)
    {f : ι → Word m → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun x => ∏ i ∈ S, avg fun z => f i (X x i + Y z)) - ∏ i ∈ S, avg (f i)| ≤
      2^S.card * (2^S.card * (ε + δ^l)) := by
  classical
  let T (U : Finset ι) := avg (fun x => ∏ i ∈ U, drift Y (f i) (X x i)) *
    ∏ i ∈ S \ U, avg (f i)
  have hx (x : Ω) (i : ι) : avg (fun z => f i (X x i + Y z)) =
      drift Y (f i) (X x i) + avg (f i) := (sub_add_cancel _ _).symm
  have eq : avg (fun x => ∏ i ∈ S, avg fun z => f i (X x i + Y z)) =
      ∑ U ∈ S.powerset, T U := by
    simp only [hx, prod_add, Avg.sum, Avg.mulc, T]
  have zero : T ∅ = ∏ i ∈ S, avg (f i) := by simp [T, Avg.const]
  rw [eq, ← zero, ← sum_erase_add _ _ (empty_mem_powerset S), add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let C := (2 : ℝ)^S.card * (ε + δ^l)
  have bound (U : Finset ι) (hU : U ∈ S.powerset.erase ∅) : |T U| ≤ C := by
    obtain ⟨hn, hs⟩ := mem_erase.mp hU
    have hu := mem_powerset.mp hs
    unfold T
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_means _ hf)).trans ?_
    refine (drift_product (ne_empty_iff_nonempty.mp hn) hd
      (fun V hv => h V (Subset.trans hv hu)) Y hY hf).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (card_le_card hu)) (by positivity)
  refine (sum_le_sum bound).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold C; positivity)
  have hc := card_le_card (erase_subset ∅ S.powerset)
  rw [card_powerset] at hc
  exact_mod_cast hc

end PolylogExtractors.MultiShift

end
