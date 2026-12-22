module

public import PEMultiShiftRatioLaw

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # One field element randomizes all prefixes with separated offsets -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable {p : Plan} {ι : Type}

theorem ratio_fixed (p : Plan) (β : ι → K p.J) (x : Word p.L) (u : Word p.d) (i : ι) :
    (p.ratios β).moves p.t p.d (x + put p.L 0 u) i = (p.ratios β).moves p.t p.d x i := by
  unfold Seeds.moves
  refine sum_congr rfl fun j _ => ?_
  have h : 0+p.d ≤ p.zStart j.val := by rw [Nat.zero_add]; exact Nat.le_add_right _ _
  simp only [ratios]
  rw [disjoint_put (.inr h)]

theorem prefix_offset (p : Plan) (β : ι → K p.J) (T : K p.J) (i : ι) :
    p.P (T+β i) = window p.d 0 (p.encode T) + (p.ratios β).moves p.t p.d (p.encode T) i +
      window p.d 0 (p.encode (β i)) := by
  simp only [P, prefixKey, Seeds.moves, ratios, map_add, Window.add]
  rw [add_right_comm]

theorem prefix_compare (hp : p.Valid) {I : Finset ι} (hc : I.card ≤ 2^p.t)
    {β : ι → K p.J} (hb : ∀ j, j < p.t → Set.InjOn (p.zCoord j ∘ β) I)
    {f : ι → Word p.d → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun T => ∏ i ∈ I, f i (p.P (T + β i))) - ∏ i ∈ I, avg (f i)| ≤ 1/2^(50*p.A) := by
  let g (i : ι) (x : Word p.d) := f i (x + window p.d 0 (p.encode (β i)))
  let F (x : Word p.L) (u : Word p.d) :=
    ∏ i ∈ I, g i (u + (p.ratios β).moves p.t p.d x i)
  have he : avg (fun T => ∏ i ∈ I, f i (p.P (T + β i))) = avg (fun x => avg (F x)) := by
    simp only [p.prefix_offset β]
    refine (Avg.reindex p.encode.toEquiv (fun x => F x (window p.d 0 x))).trans ?_
    exact resample (by rw [Nat.zero_add]; exact p.d_le_L) F
      (by intro x y z; simp only [F, ratio_fixed])
  rw [he]
  have H := (ratios_sound hp hb).compare hp hp.d_le hc (f := g) (fun i x => hf i _)
  have e (i : ι) : avg (g i) = avg (f i) := translate (f i) _
  simp only [e] at H
  exact H

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Randomizing all selected prefixes from one constant term -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
open MultiShift Fresh
variable {p : Plan} {I : Finset (Suffix p)} {a : Word p.addr}

theorem panel_bound {J : Type} (s : Finset J) {g : J → ℝ} (h : Weight g) :
    |∏ i ∈ s, g i| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)

/-- Average over the first block with the remaining word fixed. -/
@[expose] def sectionMean (F : Input p m → ℝ) (w : Word m) :=
  avg fun v => F (v,w)

theorem section_weight {F : Input p m → ℝ} (hf : Weight F) :
    Weight (sectionMean F) := fun _ => MultiShift.abs_mean fun _ => hf _

theorem randomize (hp : p.Valid) (hi : I.card ≤ 2^p.t)
    {F : Input p m → ℝ} (hf : Weight F) {c : Word m}
    (h : clear q I a c) :
    |redraw p q I a F c - ∏ i ∈ I, sectionMean F (c+p.W m a i)| ≤ 1/2^(50*p.A) := by
  let g (i : Suffix p) (v : Word p.d) := F (code p i a + v,c+p.W m a i)
  have he (i : Suffix p) : avg (g i) = sectionMean F (c+p.W m a i) :=
    Avg.reindex (Equiv.addLeft (code p i a)) (fun z => F (z,c+p.W m a i))
  have H := Plan.prefix_compare hp hi h (f := g) (fun i x => hf _)
  simp only [he] at H
  have E : p.decode (p.encode (drift p q a c)) = drift p q a c :=
    LinearEquiv.symm_apply_apply _ _
  have er := Avg.reindex p.decode.toEquiv
    (fun T => ∏ i ∈ I, F (sample p q a T (drift p q a c) c i))
  unfold redraw drawn
  simp only [E]
  simp only [LinearEquiv.coe_toEquiv] at er
  rw [er]
  exact H

theorem prefix_error (hp : p.Valid) (hi : I.card ≤ 2^p.t)
    {F : Input p m → ℝ} (hf : Weight F) (a : Word p.addr) (c : Word m) :
    |redraw p q I a F c - ∏ i ∈ I, sectionMean F (c+p.W m a i)| ≤
      1/2^(50*p.A) + 2*bit (¬clear q I a c) := by
  by_cases h : clear q I a c
  · simpa only [bit,h,not_true_eq_false,↓reduceIte,mul_zero,add_zero] using randomize hp hi hf h
  · have hx : |redraw p q I a F c| ≤ 1 :=
      MultiShift.abs_mean fun _ => panel_bound I (fun _ => hf _)
    have hy : |∏ i ∈ I, sectionMean F (c+p.W m a i)| ≤ 1 :=
      panel_bound I (fun _ => section_weight hf _)
    refine (abs_sub _ _).trans ((add_le_add hx hy).trans ?_)
    rw [bit,ite_eq_left h,mul_one,one_add_one_eq_two]
    exact le_add_of_nonneg_left (by positivity)

end PolylogExtractors.Matched

end

/-! ## Separating the direction seeds and refreshing the common point -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable {p : Plan} {m : ℕ} {ι : Type}

theorem alpha_fixed (p : Plan) (a : Word p.addr) (r : Word (p.v+p.v)) (i : Word p.b) :
    p.alpha (a + put p.addr 0 r) i = p.alpha a i := by
  unfold alpha
  apply congrArg p.decode
  refine sum_congr rfl fun j _ => ?_
  have h : 0+(p.v+p.v) ≤ p.aStart j.val := by
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  rw [disjoint_put (.inr h)]

theorem refresh (p : Plan) (r : Word (p.v+p.v)) (a : Word p.addr)
    (I : Finset ι) (i : ι → Word p.b) (f : ι → Word m → ℝ) :
    avg (fun c => ∏ k ∈ I, f k (c + p.beam m r (p.alpha a (i k)))) =
    avg (fun c => avg fun u => ∏ k ∈ I, f k (c + p.beam m r (u+p.alpha a (i k)))) := by
  rw [Avg.interchange (fun c u => ∏ k ∈ I, f k (c + p.beam m r (u+p.alpha a (i k))))]
  let F (c : Word m) := ∏ k ∈ I, f k (c + p.beam m r (p.alpha a (i k)))
  refine (Avg.const (X := K p.J) (avg F)).symm.trans (Avg.cong fun u => ?_)
  rw [← translate F (p.beam m r u)]
  simp only [F, beam, proj_add, add_assoc]

theorem line_eq (p : Plan) (I : Finset ι) (i : ι → Word p.b) (f : ι → Word m → ℝ) :
    avg (fun a => avg fun c => ∏ k ∈ I, f k (c + p.W m a (i k))) =
    avg (fun r => avg fun c => avg fun a => avg fun u =>
      ∏ k ∈ I, f k (c + p.beam m r (u+p.alpha a (i k)))) := by
  let F (a : Word p.addr) (r : Word (p.v+p.v)) :=
    avg fun c => ∏ k ∈ I, f k (c + p.beam m r (p.alpha a (i k)))
  have H := resample (s := 0) (w := p.v+p.v) (D := p.addr)
    (by rw [Nat.zero_add]; exact p.addr_low) F (by
      intro a r y
      simp only [F, p.alpha_fixed])
  refine H.trans ?_
  rw [Avg.interchange]
  refine Avg.cong fun r => ?_
  simp only [F, refresh]
  rw [Avg.interchange]

end Plan

end PolylogExtractors.MultiShift

end

/-! ## The one-line product estimate for distinct suffixes -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

/-- A single shared address suffices for all the suffixes. -/
theorem line {p : Plan} (hp : p.Valid) {m : ℕ} (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    {ι : Type} {I : Finset ι} (hc : I.card ≤ 2^p.t)
    {i : ι → Word p.b} (hi : Set.InjOn i I)
    {f : ι → Word m → ℝ} (hf : ∀ k, Weight (f k)) :
    |avg (fun a => avg fun c => ∏ k ∈ I, f k (c + p.W m a (i k))) -
      ∏ k ∈ I, avg (f k)| ≤ 1/2^(49*p.A) := by
  rw [line_eq]
  have h := hp.pos
  refine le_trans ?_ (add_reciprocals (a := 50*p.A) (b := 50*p.A) (by omega) (by omega))
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (line_cost hp hm hL hc hf))
  exact avg_cost fun r => avg_cost fun c =>
    alpha_compare hp hi hc (f := fun k u => f k (c + p.beam m r u)) (fun k _ => hf k _)

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Comparison with independent trials for the refreshed preimages -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
open MultiShift Fresh
variable {p : Plan} {I : Finset (Suffix p)} {a : Word p.addr}

theorem nested_cost {X Y : Type} [Fintype X] [Fintype Y]
    {f g h : X → Y → ℝ} (he : ∀ x y, |f x y - g x y| ≤ h x y) :
    |avg (fun x => avg (f x)) - avg (fun x => avg (g x))| ≤ avg (fun x => avg (h x)) := by
  rw [← Avg.sub]
  refine (Avg.abs_le _).trans (Avg.mono fun x => ?_)
  rw [← Avg.sub]
  exact (Avg.abs_le _).trans (Avg.mono (he x))

theorem decouple (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    (hq : 1 ≤ q) (h : q*p.L+q*p.L ≤ m) (hi : I.card ≤ 2^p.t)
    {F : Input p m → ℝ} (hf : Weight F) :
    |avg (fun a => avg (redraw p q I a F)) - avg F ^ I.card| ≤ 1/2^(48*p.A) := by
  have ha := hp.pos
  have H := Plan.line hp hm hL hi (i := id) (fun _ _ _ _ e => e)
    (f := fun _ => sectionMean F) (fun _ => section_weight hf)
  have mean : avg (sectionMean F) = avg F := by
    rw [Avg.product F]
    exact Avg.interchange (fun w v => F (v,w))
  simp only [id_eq,mean,prod_const] at H
  refine (abs_sub_le _ _ _).trans ((add_le_add ?_ H).trans
    (add_reciprocals (a := 49*p.A) (by omega) (by omega)))
  refine (nested_cost (prefix_error (q := q) hp hi hf)).trans ?_
  simp only [Avg.add,Avg.cmul,Avg.const]
  have H' := mul_le_mul_of_nonneg_left (clear_loss hp hm hL hq h hi) (by norm_num : (0:ℝ) ≤ 2)
  have hh : (2:ℝ) * (1/2^(60*p.A)) ≤ 1/2^(50*p.A) := by
    simpa only [pow_one] using History.Schedule.scaled_fee (by omega : 1+50*p.A ≤ 60*p.A)
  exact (add_le_add le_rfl (H'.trans hh)).trans (add_reciprocals (by omega) (by omega))

end PolylogExtractors.Matched

end

/-! ## Testing a fixed subset of the preimages -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open MultiShift Fresh

variable {p : Plan} {I : Finset (Suffix p)} {u ρ : ℕ}

theorem pair_test {r : ℕ} (e : p.d+r=n) (h : Weave r n (q*p.L) m)
    (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n) (hq : 1 ≤ q)
    (hk : fee p ρ ≤ q*p.L) {F : Word n → Word n → ℝ}
    (hf : ClassTest ρ u F) (hu : u ≤ p.b) (hi : I.card ≤ 2^p.t) :
    |avg (fun z : Kept p m => ∏ i ∈ I, pairRow p e h F (pull p q z i)) -
      avg (pairRow p e h F) ^ I.card| ≤ 1/2^(47*p.A) := by
  have ha := hp.pos
  have hq' : q*p.L+q*p.L ≤ m := h.fit ▸ Nat.le_add_right _ _
  have h₁ := avg_cost (pair_refresh p e h p.L_pos hk hf (tests_cost hp hu hi))
  have h₂ := decouple hp hm hL hq hq' hi
    (show Weight (pairRow p e h F) from fun _ => hf.bound _ _)
  rw [Avg.product]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans
    (add_reciprocals (by have := p.L_low; omega) (by omega)))

theorem test_avg {X : Type} [Fintype X] [Nonempty X]
    {f h g : X → ℝ} {δ : ℝ} (hg : Weight g) (hc : ∀ x, |f x-h x| ≤ δ) :
    |avg (fun x => g x * f x) - avg (fun x => g x * h x)| ≤ δ := by
  refine avg_cost fun x => ?_
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hc x)

theorem extend (Y : Word l ↪ Word n) {g : Word l → ℝ} (hg : Weight g) :
    ∃ w : Word n → ℝ, Weight w ∧ ∀ y, w (Y y) = g y := by
  let r := Function.invFun Y
  exact ⟨fun x => g (r x),fun _ => hg _,fun _ =>
    congrArg g (Function.leftInverse_invFun Y.injective _)⟩

end PolylogExtractors.Matched

end

/-! ## Testing any prescribed subset with the disclosed summand -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open MultiShift Fresh
variable {p : Plan} {I : Finset (Suffix p)} {u ρ : ℕ}

theorem sum_test (e : p.d+m=n) (Y : Word l ↪ Word n)
    (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n) (hq : 1 ≤ q)
    (h : q*p.L+q*p.L ≤ m) (hk : fee p ρ+(n-(q*p.L+q*p.L)) ≤ l)
    {F : Word n → Word n → ℝ} (hf : ClassTest ρ u F)
    (hu : u ≤ p.b) (hi : I.card ≤ 2^p.t) {g : Word l → ℝ} (hg : Weight g) :
    |avg (fun y => g y * avg (fun z : Kept p m =>
        ∏ i ∈ I, sumRow p e F (Y y) (pull p q z i))) -
      avg (fun y => g y * avg (sumRow p e F (Y y)) ^ I.card)| ≤ 1/2^(47*p.A) := by
  obtain ⟨w,hw,hwg⟩ := extend Y hg
  have hν := Ordered.image_source Y Y.injective (le_refl l)
  have h₁ := avg_cost (sum_refresh p e hν p.L_pos h hk hf hw (tests_cost hp hu hi))
  simp only [Ordered.uniform_pull,hwg] at h₁
  have swap (f : Word p.addr → Word l → ℝ) :
      avg (fun a => avg fun y => g y * f a y) = avg (fun y => g y * avg fun a => f a y) := by
    rw [Avg.interchange]
    simp only [Avg.cmul]
  simp only [swap] at h₁
  have H (y : Word l) := decouple hp hm hL hq h hi
    (show Weight (sumRow p e F (Y y)) from fun _ => hf.bound _ _)
  have h₂ := test_avg hg H
  have ha := hp.pos
  have h₃ := h₁.trans (History.Schedule.scaled_fee (by have := p.d_le_L; have := p.L_low; omega :
      p.d+48*p.A ≤ 8*p.L))
  refine le_trans ?_ (add_reciprocals (a := 48*p.A) (b := 48*p.A) (by omega) (by omega))
  simp only [Avg.product (X := Word p.addr) (Y := Word m)]
  exact (abs_sub_le _ _ _).trans (add_le_add h₃ h₂)

end PolylogExtractors.Matched

end

/-! ## Binomial moments count unordered subsets of distinct suffixes -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
open Fresh MultiShift
variable {p : Plan} {Y : Type} [Fintype Y]

theorem expand {X : Type} [Fintype X] (P : X → Prop) (j : ℕ) :
    (Nat.choose (univ.filter P).card j : ℝ) =
      ∑ s ∈ (univ : Finset X).powersetCard j, ∏ i ∈ s, bit (P i) := by
  have he : (univ.filter P).powersetCard j =
      (univ.powersetCard j).filter (fun s => ∀ i ∈ s, P i) := by
    ext s
    simp only [mem_powersetCard,mem_filter,Finset.subset_iff,mem_univ,true_and]
    tauto
  rw [← card_powersetCard,he,← sum_boole]
  simp only [bit,prod_boole]
  refine sum_congr rfl fun s _ => ?_
  congr 1

/-- Count suffix choices whose reconstructed input satisfies `D`. -/
@[expose] def count (q : ℕ) (D : Input p m → Prop) (z : Kept p m) :=
  (univ.filter fun i => D (pull p q z i)).card

theorem products (D : Y → Input p m → Prop) (g : Y → ℝ) (j : ℕ) :
    avg (fun y => g y * avg (fun z => ((count q (D y) z).choose j:ℝ))) =
      ∑ s ∈ (univ : Finset (Suffix p)).powersetCard j,
        avg (fun y => g y * avg fun z => ∏ i ∈ s, bit (D y (pull p q z i))) := by
  simp only [count,expand,Avg.sum,mul_sum]

theorem powers (D : Y → Input p m → Prop) (g : Y → ℝ) (j : ℕ) :
    avg (fun y => g y * (((2^p.b:ℕ).choose j:ℝ) * avg (fun x => bit (D y x))^j)) =
      ∑ _s ∈ (univ : Finset (Suffix p)).powersetCard j,
        avg (fun y => g y * avg (fun x => bit (D y x))^j) := by
  simp only [sum_const,card_powersetCard,card_univ,TV.card,nsmul_eq_mul,
    ← Avg.cmul]
  exact Avg.cong fun _ => mul_left_comm _ _ _

end PolylogExtractors.Matched

end
