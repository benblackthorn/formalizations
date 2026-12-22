module

public import PEMultiShiftConvolution

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # Comparison after a new scale of shifts -/

section

namespace PolylogExtractors.MultiShift
open Finset

namespace Seeds

variable {D m j : ℕ} {p : Plan} {ι : Type} {Y : Seeds p D ι} {ε δ : ℝ} {S I : Finset ι}

/-- The uniform common translate handles the base case of one test. -/
theorem initial (Y : Seeds p D ι) (hs : S.card ≤ 1) (he : 0 ≤ ε) :
    Good S (Y.sample (m := m) 0) ε := by
  intro f hf
  by_cases h : S = ∅
  · simpa only [h, prod_empty, Avg.const, sub_self, abs_zero] using he
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs (Nat.succ_le_iff.mpr
    (card_pos.mpr (ne_empty_iff_nonempty.mp h))))
  rw [Avg.product]
  simp only [prod_singleton, sample, translate, Avg.const, sub_self, abs_zero]
  exact he

theorem next (hj : j < p.t) (hi : S ⊆ I) (hs : S.card ≤ arity j)
    (hsound : Y.Sound I) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (h : ∀ U ⊆ S, U.card ≤ 2^j → Good U (Y.sample (m := m) j) ε)
    (hb : ∀ a : Word m, a ≠ 0 → |avg (fun z => phase a (shift (p.sIndex j) m z))| ≤ δ) :
    Good S (Y.sample (m := m) (j+1))
      (1/2^(200*p.A) + 2^S.card * (2^S.card * (ε + δ^(2^j)))) := by
  intro f hf
  rw [Y.restart hj]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (convolve hd he h (shift (p.sIndex j) m) hb hf))
  rw [← Avg.sub]
  refine (Avg.abs_le _).trans (Avg.le fun x => ?_)
  exact hsound j hj S hi hs (fun i z =>
    f i (Y.sample j x i + shift (p.sIndex j) m z)) fun i _ => hf i _

end Seeds

end PolylogExtractors.MultiShift

end

/-! ## Product comparison for shifts with shared randomness -/

section

namespace PolylogExtractors.MultiShift
open Finset

namespace Seeds

variable {D m : ℕ} {p : Plan} {ι : Type} {Y : Seeds p D ι} {I : Finset ι}

theorem Sound.part (h : Y.Sound I) (hm : m ≤ 2^32*p.M)
    (k : ℕ) (hk : k ≤ p.t) (S : Finset ι) (hs : S ⊆ I) (hc : S.card ≤ 2^k) :
    Good S (Y.sample (m := m) k) (p.err k) := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero] at hc
    exact initial Y hc (p.err_pos _).le
  | succ j ih =>
    have hj := Nat.lt_of_succ_le hk
    exact (next hj hs hc h (p.eta_pos j).le (p.err_pos j).le
      (fun U hu => ih hj.le U (Subset.trans hu hs)) (p.shift_at hm j)).weaken (p.err_step hc)

theorem Sound.compare (h : Y.Sound I) (hp : p.Valid) (hm : m ≤ 2^32*p.M)
    (hc : I.card ≤ 2^p.t) {f : ι → Word m → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun x => avg fun u => ∏ i ∈ I, f i (u + Y.moves p.t m x i)) -
      ∏ i ∈ I, avg (f i)| ≤ 1/2^(50*p.A) := by
  have H := h.part hm p.t (le_refl _) I (Subset.refl _) hc f hf
  rw [Avg.product] at H
  exact H.trans (p.err_hi hp)

end Seeds

end PolylogExtractors.MultiShift

end

/-! ## The interpolation shifts meet the product-test bound -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable {p : Plan} {ι : Type}

theorem keys_good (hp : p.Valid) {j : ℕ} (hj : j < p.t)
    {i : ι → Word p.b} {S : Finset ι} (hi : Set.InjOn i S) (hs : S.card ≤ arity j) :
    Good S (fun z a => p.keys j (i a) z) 0 := by
  have h : arity j - 1 + 1 = arity j := by have := arity_pos j; omega
  have H := Interp.all (j := p.sIndex j) (m := arity j - 1) (L := p.s j+p.s j)
    (n := p.aSize j) (w := p.s j+p.s j) (by rw [h]; exact le_rfl)
    (dvd_add (dvd_refl _) (dvd_refl _)) (le_refl _)
  exact interpolated_good (key := fun a => window (p.s j) 0 (i a)) H
    Interp.add (fun _ ha _ hb e => hi ha hb (Compression.pad (hp.key_width hj) e))
    (h.symm ▸ hs) (by rw [h]; exact hp.key_count hj)

theorem interpolation_sound (hp : p.Valid) {i : ι → Word p.b} {I : Finset ι}
    (hi : Set.InjOn i I) : (p.interpolation i).Sound I := by
  intro j hj U hu hc
  exact (keys_good hp hj (hi.mono hu) hc).weaken (by positivity)

theorem alpha_as_moves (p : Plan) (i : ι → Word p.b) (a : Word p.addr) (k : ι) :
    p.alpha a (i k) = p.decode ((p.interpolation i).moves p.t p.L a k) := rfl

theorem alpha_compare (hp : p.Valid) {i : ι → Word p.b} {I : Finset ι}
    (hi : Set.InjOn i I) (hc : I.card ≤ 2^p.t)
    {f : ι → K p.J → ℝ} (hf : ∀ k, Weight (f k)) :
    |avg (fun a => avg fun u => ∏ k ∈ I, f k (u + p.alpha a (i k))) -
      ∏ k ∈ I, avg (f k)| ≤ 1/2^(50*p.A) := by
  have H := (interpolation_sound hp hi).compare hp hp.L_le hc
    (f := fun k x => f k (p.decode x)) (fun k _ => hf k _)
  have eq (g : K p.J → ℝ) : avg (fun x => g (p.decode x)) = avg g :=
    Avg.reindex p.decode.toEquiv g
  have step (a : Word p.addr) := eq (fun u => ∏ k ∈ I, f k (u+p.alpha a (i k)))
  simp only [map_add, ← p.alpha_as_moves, step, eq] at H
  exact H

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Controlling two suffixes using only the first scale -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

open Classical
namespace Plan

variable {p : Plan}

/-- Contribution of the initial interpolation block to the line scalar's binary coordinates. -/
@[expose] def firstShift (p : Plan) (z : Word (p.aSize 0)) (i : Word p.b) :=
  shift (p.sIndex 0) p.L (p.keys 0 i z)

theorem first_corr (hp : p.Valid) {i k : Word p.b} (hik : i ≠ k)
    {a : Word p.L} (ha : a ≠ 0) :
    |avg (fun z => phase a (p.firstShift z i) * phase a (p.firstShift z k))| ≤ 1/2^(64*p.A) := by
  let g (r : Word (p.s 0+p.s 0)) := phase a (shift (p.sIndex 0) p.L r)
  have hw : Weight g := fun _ => (Fourier.abs_phase _ _).le
  have H := keys_good (ι := Word p.b) (i := id) (S := {i,k}) hp hp.depth
    (fun _ _ _ _ h => h) (by simp [hik, arity]) (fun _ => g) (fun _ => hw)
  simp only [prod_insert (show i ∉ ({k} : Finset _) by simp [hik]), prod_singleton, id_eq] at H
  rw [abs_nonpos_iff, sub_eq_zero] at H
  change |avg (fun z => g (p.keys 0 i z) * g (p.keys 0 k z))| ≤ _
  rw [H, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_mean hw)).trans ?_
  refine (p.shift_at hp.L_le 0 a ha).trans ?_
  simpa only [pow_zero, pow_one] using p.eta_power 0

/-- Combined scalar contribution from all interpolation blocks after the first. -/
@[expose] def later (p : Plan) (x : Word p.addr) (i : Word p.b) :=
  ∑ j : Fin (p.t-1), shift (p.sIndex (j.val+1)) p.L
    (p.keys (j.val+1) i (window (p.aSize (j.val+1)) (p.aStart (j.val+1)) x))

theorem alpha_first (hp : p.Valid) (x : Word p.addr) (i : Word p.b) :
    p.encode (p.alpha x i) = p.firstShift (window (p.aSize 0) (p.aStart 0) x) i +
      p.later x i := by
  let g (j : ℕ) := shift (p.sIndex j) p.L (p.keys j i (window (p.aSize j) (p.aStart j) x))
  have h : p.t - 1 + 1 = p.t := by have := hp.depth; omega
  have e := congrArg (fun k => ∑ j : Fin k, g j.val) h
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ] at e
  rw [alpha, encode, decode, LinearEquiv.apply_symm_apply]
  exact e.symm

theorem later_fixed (p : Plan) (x : Word p.addr) (y : Word (p.aSize 0)) (i : Word p.b) :
    p.later (x + put p.addr (p.aStart 0) y) i = p.later x i := by
  unfold later
  refine sum_congr rfl fun j _ => ?_
  rw [disjoint_put (.inr (p.a_sep 0 (j.val+1) (Nat.succ_pos _)))]

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Collision probability of two field multipliers -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

open Classical
namespace Plan

variable {p : Plan}

theorem alpha_corr (hp : p.Valid) {i k : Word p.b} (hik : i ≠ k)
    {a : Word p.L} (ha : a ≠ 0) :
    |avg (fun x => phase a (p.encode (p.alpha x i)) * phase a (p.encode (p.alpha x k)))| ≤
      1/2^(64*p.A) := by
  let F (x : Word p.addr) (z : Word (p.aSize 0)) :=
    phase a (p.firstShift z i + p.later x i) * phase a (p.firstShift z k + p.later x k)
  have hs := resample (D := p.addr) (p.a_sep 0 p.t hp.depth) F
    (by intro x y z; simp only [F, later_fixed])
  simp only [alpha_first hp]
  change |avg (fun x => F x (window (p.aSize 0) (p.aStart 0) x))| ≤ _
  rw [hs]
  refine (Avg.abs_le _).trans (Avg.le fun x => ?_)
  have he (z : Word (p.aSize 0)) : F x z =
      phase a (p.firstShift z i) * phase a (p.firstShift z k) *
        (phase a (p.later x i) * phase a (p.later x k)) := by
    simp only [F, Fourier.sum_input, mul_mul_mul_comm]
  change |avg (fun z => F x z)| ≤ _
  simp only [he, Avg.mulc, abs_mul, Fourier.abs_phase, mul_one]
  exact first_corr hp hik ha

theorem alpha_collision (hp : p.Valid) {i k : Word p.b} (hik : i ≠ k) :
    avg (fun x => if p.alpha x i = p.alpha x k then (1:ℝ) else 0) ≤
      1/2^p.L + 1/2^(64*p.A) := by
  have H := collision (fun x => p.encode (p.alpha x i)) (fun x => p.encode (p.alpha x k))
    (δ := 1/2^(64*p.A)) (by positivity) (fun _ ha => alpha_corr hp hik ha)
  simpa only [p.encode.injective.eq_iff] using H

end Plan

end PolylogExtractors.MultiShift

end

/-! ## All projected offsets separate on most lines -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
open MultiShift Fresh
variable {p : Plan} {I : Finset (Suffix p)} {a : Word p.addr}

/-- At every scale, the quadratic offsets give distinct denominator coordinates on `I`. -/
@[expose] def clear (q : ℕ) (I : Finset (Suffix p)) (a : Word p.addr) (c : Word m) :=
  ∀ j, j < p.t → Set.InjOn (p.zCoord j ∘ shift p q m a (drift p q a c)) I

theorem collisions (hp : p.Valid) (hi : I.card ≤ 2^p.t) (h : q*p.L+q*p.L ≤ m)
    (hn : window (q*p.L) 0 (p.direction m a) ≠ 0) (ha : Set.InjOn (p.alpha a) I) :
    avg (fun c : Word m => bit (¬clear q I a c)) ≤ 1/2^(100*p.A) := by
  refine le_trans ?_ (streams hp hi)
  let f (j : ℕ) (c : Word m) := ¬Set.InjOn (p.zCoord j ∘ shift p q m a (drift p q a c)) I
  have hb (c : Word m) (hc : ¬clear q I a c) : ∃ j ∈ range p.t, f j c := by
    unfold clear at hc
    push Not at hc
    obtain ⟨j,hj,hc⟩ := hc
    exact ⟨j,mem_range.mpr hj,hc⟩
  rw [← card_range p.t]
  refine union_le (range p.t) _ f hb ?_
  intro j hj
  refine inj_cost I _ (by positivity) ?_
  intro i h₁ k h₂ hik
  simp only [Function.comp_apply,shift_match h hn (fun e => hik (ha h₁ h₂ e)) (mem_range.mp hj)]
  exact Vary.cheaper (by have := p.z_low j; omega)

theorem alpha_loss (hp : p.Valid) (hi : I.card ≤ 2^p.t) :
    avg (fun a => bit (¬Set.InjOn (p.alpha a) I)) ≤ 1/2^(61*p.A) := by
  refine le_trans ?_ (cost hp hi (by omega : 61*p.A+2*p.A ≤ 63*p.A))
  refine inj_cost I _ (by positivity) fun i _ k _ hik => ?_
  have := hp.pos
  have := p.L_low
  exact (Plan.alpha_collision hp hik).trans (add_reciprocals (by omega) (by omega))

theorem dir_loss (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    (hq : 1 ≤ q) (h : q*p.L+q*p.L ≤ m) :
    avg (fun a => bit (window (q*p.L) 0 (p.direction m a) = 0)) ≤ 1/2^(100*p.A) := by
  have hs : p.L ≤ q*p.L := Nat.le_mul_of_pos_left _ hq
  refine le_trans (Avg.mono ?_) ((Plan.direction_zero hm hL (j := 0) (by omega)).trans
    (add_reciprocals (by have := p.L_low; have := hp.pos; omega) (by have := hp.pos; omega)))
  intro a
  by_cases hz : window (q*p.L) 0 (p.direction m a) = 0
  · have hh := congrArg (window p.L 0) hz
    rw [Readout.Stream.in_prefix (by omega : 0+p.L ≤ q*p.L)] at hh
    have e : window p.L 0 (p.direction m a) = 0 := hh.trans (by
      funext t
      simp [window,digit])
    simp only [bit,hz,zero_mul,e,map_zero,↓reduceIte,le_rfl]
  · simp only [bit,hz,↓reduceIte]
    split <;> simp

end PolylogExtractors.Matched

end

/-! ## The exceptional fraction on the address and the line -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
open MultiShift Fresh
variable {p : Plan} {I : Finset (Suffix p)} {a : Word p.addr}

theorem clear_loss (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    (hq : 1 ≤ q) (h : q*p.L+q*p.L ≤ m) (hi : I.card ≤ 2^p.t) :
    avg (fun a => avg fun c : Word m => bit (¬clear q I a c)) ≤ 1/2^(60*p.A) := by
  have h₀ : 0 ≤ 1/(2:ℝ)^(100*p.A) := by positivity
  have h₁ (a : Word p.addr) :
      avg (fun c : Word m => bit (¬clear q I a c)) ≤
      bit (¬Set.InjOn (p.alpha a) I) +
      (bit (window (q*p.L) 0 (p.direction m a) = 0) + 1/2^(100*p.A)) := by
    by_cases ha : Set.InjOn (p.alpha a) I
    · by_cases hz : window (q*p.L) 0 (p.direction m a) = 0
      · simp only [bit,ha,not_true_eq_false,hz,↓reduceIte,zero_add]
        refine Avg.le fun c => ?_
        split
        · exact le_add_of_nonneg_right h₀
        · exact add_nonneg zero_le_one h₀
      · simpa only [bit,ha,not_true_eq_false,hz,↓reduceIte,zero_add] using collisions hp hi h hz ha
    · refine Avg.le fun c => ?_
      simp only [bit,ha,not_false_eq_true,↓reduceIte]
      split_ifs <;> first | exact le_add_of_nonneg_right (by positivity) | positivity
  refine (Avg.mono h₁).trans ?_
  rw [Avg.add,Avg.add,Avg.const]
  have := hp.pos
  have mid := (add_le_add (dir_loss hp hm hL hq h) (le_refl (1/(2:ℝ)^(100*p.A)))).trans
    (add_reciprocals (d := 99*p.A) (by omega) (by omega))
  exact (add_le_add (alpha_loss hp hi) mid).trans (add_reciprocals (by omega) (by omega))

end PolylogExtractors.Matched

end

/-! ## Replacing one arbitrary test by its binary characters -/

section

namespace PolylogExtractors.MultiShift
open Thick Finset

variable {Ω : Type} [Fintype Ω] {m : ℕ}

/-- Linearity in one test permits Fourier expansion while holding all
other test weights fixed. -/
theorem exchange (X : Ω → Word m) (w : Ω → ℝ) (c : ℝ)
    {δ : ℝ}
    (h : ∀ a, |avg (fun x => w x * phase a (X x)) - c * avg (phase a)| ≤ δ)
    {f : Word m → ℝ} (hf : Weight f) :
    |avg (fun x => w x * f (X x)) - c * avg f| ≤ (2:ℝ)^m * δ := by
  let F (a : Word m) := avg (fun x => w x * phase a (X x)) - c * avg (phase a)
  have hmean : avg f = ∑ a, hat f a * avg (phase a) := by
    refine (Avg.cong (inversion f)).trans ?_
    rw [Avg.sum]
    simp only [Avg.cmul]
  have he : avg (fun x => w x * f (X x)) - c * avg f = ∑ a, hat f a * F a := by
    rw [hmean]
    simp only [F, mul_sub, sum_sub_distrib]
    congr 1
    · simp_rw [inversion f, mul_sum, mul_left_comm (w _) (hat f _)]
      rw [Avg.sum]
      simp only [Avg.cmul]
    · simp only [mul_sum, mul_left_comm c]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (a : Word m) : |hat f a * F a| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hat_abs hf _)).trans (h a)
  simpa only [sum_const, card_univ, nsmul_eq_mul, TV.card_real]
    using sum_le_sum (s := univ) fun a _ => hu a

end PolylogExtractors.MultiShift

end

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

/-- Decode the first half of the seed as the denominator offset. -/
@[expose] def base (j : ℕ) (z : Word (deg j+deg j)) :=
  (bits j).symm (window (deg j) 0 z)

/-- Decode the second half of the seed as the numerator offset. -/
@[expose] def top (j : ℕ) (z : Word (deg j+deg j)) :=
  (bits j).symm (window (deg j) (deg j) z)

theorem left_half (x y : Word m) : window m 0 (Fin.append x y) = x :=
  Lengths.appended x y

theorem right_half (x y : Word m) : window m m (Fin.append x y) = y :=
  Readout.window_append_right x y

theorem quotient_pair (w : ℕ) (z x : K j) (r : Word (deg j+deg j)) :
    quotient j w (Fin.append (bits j z) (bits j x) + r) =
      window w 0 (bits j ((x+top j r)/(z+base j r))) := by
  simp only [quotient, Window.add, left_half, right_half, map_add,
    LinearEquiv.symm_apply_apply, top, base]

theorem base_window {D s : ℕ} (x : Word D) :
    base j (window (deg j+deg j) s x) = (bits j).symm (window (deg j) s x) := by
  rw [base, Matched.nested (show 0+deg j ≤ deg j+deg j by omega), Nat.add_zero]

end PolylogExtractors.MultiShift

end

/-! ## A numerator that retains every nonzero residue -/

section

namespace PolylogExtractors.MultiShift
open Polynomial Finset

open Classical
variable {F ι : Type} [Field F] {S : Finset ι} {b c : ι → F}

/-- Common numerator of the sum of fractions cᵢ/(X + bᵢ) over S. -/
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

/-! ## Few zeros of a sum of reciprocals -/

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

/-- Additive character equal to one exactly when the constant coefficient vanishes. -/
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
