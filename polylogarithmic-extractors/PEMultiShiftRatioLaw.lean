module

public import PEMultiShiftExchange

public section
noncomputable section

/-! # Passing from tuple characters to all separate tests -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {Ω ι : Type} [Fintype Ω] {m : ℕ} {δ : ℝ}

theorem exchange_all (S : Finset ι) (X : Ω → ι → Word m) (w : Ω → ℝ) (c : ℝ)
    (h : ∀ a : ι → Word m,
      |avg (fun x => w x * ∏ i ∈ S, phase (a i) (X x i)) -
        c * ∏ i ∈ S, avg (phase (a i))| ≤ δ)
    {f : ι → Word m → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun x => w x * ∏ i ∈ S, f i (X x i)) - c * ∏ i ∈ S, avg (f i)| ≤
      (2:ℝ)^(m*S.card) * δ := by
  classical
  induction S using Finset.induction_on generalizing w c with
  | empty =>
    simpa only [card_empty, mul_zero, pow_zero, one_mul, prod_empty] using h 0
  | @insert i S hi ih =>
    have step (a : Word m) :
        |avg (fun x => (w x * ∏ k ∈ S, f k (X x k)) * phase a (X x i)) -
          (c * ∏ k ∈ S, avg (f k)) * avg (phase a)| ≤ 2^(m*S.card)*δ := by
      have H := ih (fun x => w x * phase a (X x i)) (c * avg (phase a)) (by
        intro b
        have h' := h (Function.update b i a)
        simp only [prod_insert hi, Function.update_self, ← mul_assoc] at h'
        have eq (k : ι) (hk : k ∈ S) : Function.update b i a k = b k :=
          Function.update_of_ne (by rintro rfl; exact hi hk) _ _
        simpa only [show (∏ k ∈ S, avg (phase (Function.update b i a k))) =
          ∏ k ∈ S, avg (phase (b k)) from prod_congr rfl fun k hk => by rw [eq k hk],
          show ∀ x, (∏ k ∈ S, phase (Function.update b i a k) (X x k)) =
            ∏ k ∈ S, phase (b k) (X x k) from fun x =>
              prod_congr rfl fun k hk => by rw [eq k hk]] using h')
      simpa only [mul_right_comm _ (phase a _) _, mul_right_comm c (avg (phase a)) _] using H
    have H := exchange (fun x => X x i) (fun x => w x * ∏ k ∈ S, f k (X x k))
      (c * ∏ k ∈ S, avg (f k)) step (hf i)
    rw [card_insert_of_notMem hi, Nat.mul_succ, add_comm, pow_add, mul_assoc]
    simpa only [prod_insert hi, mul_assoc, mul_comm (f i _) _, mul_comm (avg (f i)) _] using H

end PolylogExtractors.MultiShift

end

/-! ## Converting a binary character into a field multiplier -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {j m : ℕ}

/-- All low-bit characters use the same constant-coefficient functional.
A shorter output keeps distinct characters as long as its bits fit. -/
theorem multiplier (h : m ≤ deg j) (a : Word m) :
    ∃ c : K j, (a ≠ 0 → c ≠ 0) ∧ ∀ y : K j,
      phase a (window m 0 (bits j y)) = Bit.phase (Bit.scalar (c*y)) := by
  let τ := (AddMonoidHom.mk' (Bit.scalar (j := j)) Bit.scalar_add).toZModLinearMap 2
  have ht : τ ≠ 0 := by
    intro he
    have H : Bit.scalar (1 : K j) = 0 := LinearMap.congr_fun he 1
    exact one_ne_zero ((Bit.scalar_one j).symm.trans H)
  let e := Amplify.Chord.identify (fun x y : K j => τ (x*y))
    (fun x y => congrArg τ (mul_comm x y))
    (fun x y z => by rw [mul_add, map_add])
    (fun _ hz => Amplify.Chord.separates ht hz)
  let L : K j →ₗ[ZMod 2] Word m := (AddMonoidHom.mk'
    (fun x => window m 0 (bits j x)) (by intro x y; rw [map_add, Window.add])).toZModLinearMap 2
  let c := e.symm ((Flat.linear a).comp L)
  have he : e c = (Flat.linear a).comp L := e.apply_symm_apply _
  refine ⟨c, ?_, fun y => ?_⟩
  · intro ha hc
    apply ha
    have H : Flat.linear a = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := Window.onto h x
      obtain ⟨y,rfl⟩ := (bits j).surjective z
      change ((Flat.linear a).comp L) y = 0
      rw [← he, hc, map_zero]
      rfl
    rw [← Flat.coords_linear a, H]
    rfl
  · rw [Fourier.swap]
    change sign (((Flat.linear a).comp L) y = 0) = sign (e c y = 0)
    rw [he]

end PolylogExtractors.MultiShift

end

/-! ## Splitting the two coordinates of a quotient seed -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {j m : ℕ}

@[expose] def base (j : ℕ) (z : Word (deg j+deg j)) :=
  (bits j).symm (window (deg j) 0 z)

@[expose] def top (j : ℕ) (z : Word (deg j+deg j)) :=
  (bits j).symm (window (deg j) (deg j) z)

theorem left_half (x y : Word m) : window m 0 (Fin.append x y) = x := by
  funext i
  rw [window, Nat.zero_add, digit, dite_eq_left (show i.val < m+m by omega)]
  exact Fin.append_left x y i

theorem right_half (x y : Word m) : window m m (Fin.append x y) = y := by
  funext i
  rw [window, digit, dite_eq_left (show m+i.val < m+m by omega)]
  exact Fin.append_right x y i

theorem quotient_pair (w : ℕ) (z x : K j) (r : Word (deg j+deg j)) :
    quotient j w (Fin.append (bits j z) (bits j x) + r) =
      window w 0 (bits j ((x+top j r)/(z+base j r))) := by
  simp only [quotient, Window.add, left_half, right_half, map_add,
    LinearEquiv.symm_apply_apply, top, base]

theorem base_window {D s : ℕ} (x : Word D) :
    base j (window (deg j+deg j) s x) = (bits j).symm (window (deg j) s x) := by
  unfold base
  apply congrArg (bits j).symm
  funext i
  rw [window, Nat.zero_add, digit, dite_eq_left (show i.val < deg j+deg j by omega)]
  rfl

end PolylogExtractors.MultiShift

end

/-! ## A numerator that retains every nonzero residue -/

section

namespace PolylogExtractors.MultiShift
open Polynomial Finset

open Classical
variable {F ι : Type} [Field F] {S : Finset ι} {b c : ι → F}

@[expose] def numerator (S : Finset ι) (b c : ι → F) : F[X] :=
  ∑ i ∈ S, C (c i) * ∏ j ∈ S.erase i, (X + C (b j))

theorem numerator_ne (hb : Set.InjOn b S) (hc : ∃ i ∈ S, c i ≠ 0) :
    numerator S b c ≠ 0 := by
  obtain ⟨i,hi,hc⟩ := hc
  intro h
  have e := congrArg (eval (-b i)) h
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod,
    eval_add, eval_X, eval_zero] at e
  rw [sum_eq_single_of_mem i hi] at e
  · apply (mul_ne_zero hc ?_) e
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    have hne := ne_of_mem_erase hj
    intro eq
    exact hne (hb (mem_of_mem_erase hj) hi ((neg_add_eq_zero.mp eq).symm))
  · intro j _ hji
    rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm,hi⟩) (neg_add_cancel (b i)), mul_zero]

theorem numerator_deg (S : Finset ι) (b c : ι → F) :
    (numerator S b c).natDegree ≤ S.card := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi]
  omega

theorem numerator_eval (S : Finset ι) (b c : ι → F) (z : F)
    (hz : ∀ i ∈ S, z + b i ≠ 0) :
    eval z (numerator S b c) =
      (∏ j ∈ S, (z + b j)) * ∑ i ∈ S, c i / (z + b i) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← S.prod_erase_mul (fun j => z + b j) hi, mul_assoc, mul_div_cancel₀ _ (hz i hi), mul_comm]

end PolylogExtractors.MultiShift

end

/-! ## Few exceptions to cancellation of a sum of reciprocals -/

section

namespace PolylogExtractors.MultiShift
open Polynomial Finset

open Classical
variable {F ι : Type} [Field F] [Fintype F] {S : Finset ι} {b c : ι → F}

theorem few (hb : Set.InjOn b S) (hc : ∃ i ∈ S, c i ≠ 0) :
    (univ.filter fun z : F => (∑ i ∈ S, c i / (z + b i)) = 0).card ≤ 2*S.card := by
  let g : F[X] := ∏ j ∈ S, (X + C (b j))
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun j _ => X_add_C_ne_zero _
  have hdeg : g.natDegree ≤ S.card := by
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, le_refl]
  have hn := numerator_ne hb hc
  rw [two_mul]
  refine le_trans (card_le_degree_of_subset_roots (p := g * numerator S b c) ?_)
    (natDegree_mul_le.trans (Nat.add_le_add hdeg (numerator_deg _ _ _)))
  intro z hz
  rw [mem_roots (mul_ne_zero hg hn), IsRoot.def, eval_mul]
  by_cases h : ∀ i ∈ S, z + b i ≠ 0
  · rw [numerator_eval _ _ _ _ h, (mem_filter.mp hz).2, mul_zero, mul_zero]
  push Not at h
  obtain ⟨i,hi,hz⟩ := h
  simp only [g, eval_prod, eval_add, eval_X, eval_C]
  rw [prod_eq_zero hi hz, zero_mul]

end PolylogExtractors.MultiShift

end

/-! ## Character multiplication for the rational shifts -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

open Classical

variable {j : ℕ} {ι : Type}

@[expose] def chi (x : K j) : ℝ := Bit.phase (Bit.scalar x)

theorem chi_add (x y : K j) : chi (x+y) = chi x * chi y := by
  rw [chi, Bit.scalar_add, ← Bit.product]
  rfl

theorem chi_prod (S : Finset ι) (x : ι → K j) :
    (∏ i ∈ S, chi (x i)) = chi (∑ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi, Bit.scalar, Bit.phase, sign]
  | @insert i S hi ih => rw [prod_insert hi, sum_insert hi, chi_add, ih]

theorem ratio_term (x y z c : K j) :
    chi (c*((x+y)/z)) = chi (x * (c/z)) * chi (y * (c/z)) := by
  rw [← chi_add]
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem ratio_mean (S : Finset ι) (c b y : ι → K j) (z : K j) :
    |avg (fun x => ∏ i ∈ S, chi (c i * ((x+y i)/(z+b i))))| ≤
      if (∑ i ∈ S, c i / (z+b i)) = 0 then 1 else 0 := by
  simp only [ratio_term, prod_mul_distrib, chi_prod, ← mul_sum, Avg.mulc]
  rw [abs_mul]
  have h (a : K j) : |chi a| = 1 := by unfold chi Bit.phase sign; split <;> simp
  rw [h, mul_one]
  simp only [chi, Bit.scalar_mean]
  split <;> simp

theorem ratio_bound (S : Finset ι) (c b y : ι → K j)
    (hb : Set.InjOn b S) (hc : ∃ i ∈ S, c i ≠ 0) :
    |avg (fun z => avg fun x => ∏ i ∈ S, chi (c i * ((x+y i)/(z+b i))))| ≤
      2*(S.card:ℝ)/2^deg j := by
  refine (Avg.abs_le _).trans ((Avg.mono (ratio_mean S c b y)).trans ?_)
  rw [avg, sum_boole, Tower.card, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast few hb hc) (by positivity)

end PolylogExtractors.MultiShift

end

/-! ## Cancellation for every nontrivial character of a tuple of seed pairs -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {j m : ℕ} {ι : Type}

theorem quotient_bias (S : Finset ι) (h : m ≤ deg j)
    (r : ι → Word (deg j+deg j)) (hb : Set.InjOn (base j ∘ r) S)
    (a : ι → Word m) (ha : ∃ i ∈ S, a i ≠ 0) :
    |avg (fun z => ∏ i ∈ S, phase (a i) (quotient j m (z + r i)))| ≤
      2*(S.card:ℝ)/2^deg j := by
  choose c hc e using fun i => multiplier h (a i)
  obtain ⟨i,hi,ha⟩ := ha
  rw [Bit.pair_avg]
  simp only [quotient_pair, e]
  exact ratio_bound S c (base j ∘ r) (top j ∘ r) hb ⟨i,hi,hc i ha⟩

end PolylogExtractors.MultiShift

end

/-! ## Near independence of tuple labels from their parity tests -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] {m j : ℕ} {δ : ℝ}

theorem phase_mean_zero {a : Word m} (h : a ≠ 0) : avg (phase a) = 0 := by
  rw [avg, Fourier.sum_word, ite_eq_right h, zero_div]

theorem phase_zero (x : Word m) : phase 0 x = 1 := by simp [phase, sign]

theorem parity_good (S : Finset ι) (X : Ω → ι → Word m) (hd : 0 ≤ δ)
    (h : ∀ a : ι → Word m, (∃ i ∈ S, a i ≠ 0) →
      |avg (fun x => ∏ i ∈ S, phase (a i) (X x i))| ≤ δ) :
    Good S X (2^(m*S.card) * δ) := by
  intro f hf
  have h' (a : ι → Word m) :
      |avg (fun x => (1:ℝ) * ∏ i ∈ S, phase (a i) (X x i)) -
        1 * ∏ i ∈ S, avg (phase (a i))| ≤ δ := by
    by_cases H : ∃ i ∈ S, a i ≠ 0
    · obtain ⟨i,hi,hn⟩ := H
      simp only [one_mul, prod_eq_zero
        (f := fun k => avg (phase (a k))) hi (phase_mean_zero hn), sub_zero]
      exact h a ⟨i,hi,hn⟩
    push Not at H
    have e (x : Ω) : (∏ i ∈ S, phase (a i) (X x i)) = 1 :=
      prod_eq_one fun i hi => by rw [H i hi, phase_zero]
    have E : (∏ i ∈ S, avg (phase (a i))) = 1 :=
      prod_eq_one fun i hi => by rw [H i hi]; exact (Avg.cong phase_zero).trans (Avg.const _)
    rw [E]
    simp only [e, one_mul, Avg.const, sub_self, abs_zero]
    exact hd
  simpa only [one_mul] using exchange_all S X (fun _ => 1) 1 h' hf

theorem quotient_good (S : Finset ι) (h : m ≤ deg j)
    (r : ι → Word (deg j+deg j)) (hb : Set.InjOn (base j ∘ r) S) :
    Good S (fun z i => quotient j m (z + r i)) (2^(m*S.card) * (2*S.card/2^deg j)) :=
  parity_good S _ (by positivity) (quotient_bias S h r hb)

end PolylogExtractors.MultiShift

end

/-! ## The quotient seed pairs satisfy the dyadic hypothesis -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable {p : Plan} {ι : Type}

theorem ratio_price (hp : p.Valid) {j r : ℕ} (hj : j < p.t) (hr : r ≤ arity j) :
    (2:ℝ)^((p.s j+p.s j)*r) * (2*(r:ℝ)/2^p.e j) ≤ 1/2^(200*p.A) := by
  have h : 2^((p.s j+p.s j)*r) * (2*r) * 2^(200*p.A) ≤ 2^p.e j := by
    have hu : 2*r ≤ 2^(r+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := p.z_low j
    have := Nat.mul_le_mul_left (p.s j+p.s j) hr
    have := hp.pos
    have := hr.trans ((Valid.order hj).trans hp.scales)
    omega
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem base_inj {j : ℕ} {β : ι → K p.J} {U : Finset ι}
    (hb : Set.InjOn (p.zCoord j ∘ β) U) :
    Set.InjOn (base (p.eIndex j) ∘ (fun i => window (p.e j + p.e j) (p.zStart j)
      (p.encode (β i)))) U := by
  intro a ha b hb' e
  apply hb ha hb'
  simp only [Function.comp_apply, base_window] at e
  exact e

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Product law at one scale in the prefix construction -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable {p : Plan} {ι : Type}

theorem ratios_sound (hp : p.Valid) {β : ι → K p.J} {I : Finset ι}
    (hb : ∀ j, j < p.t → Set.InjOn (p.zCoord j ∘ β) I) : (p.ratios β).Sound I := by
  intro j hj U hu hc
  simp only [ratios, eSize]
  exact (quotient_good (m := p.s j + p.s j) (j := p.eIndex j)
    U (p.quotient_fits j) _ (base_inj (p := p) (j := j) (β := β)
      ((hb j hj).mono hu))).weaken (ratio_price hp hj hc)

end Plan

end PolylogExtractors.MultiShift

end
