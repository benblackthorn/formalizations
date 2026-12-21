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
