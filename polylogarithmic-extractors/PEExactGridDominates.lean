module

public import PEExactGridPacked

public section
noncomputable section

/-! # From point probabilities to domination with either summand retained -/

section

open Classical

namespace PolylogExtractors.Amplify.Digest

open Finset Boxes

variable {n s k r : ℕ} {A δ : ℝ} {σ : Word n → Word s}
  {p q : Word n → ℝ}

/-- A pointwise upper bound expressed as a multiple of the uniform mass. -/
@[expose] def Atoms (k : ℕ) (A : ℝ) (σ : Word n → Word s) : Prop :=
  ∀ p q : Word n → ℝ, Source p k → Source q k → ∀ t,
    (∑ x, ∑ y, if σ (x+y) = t then p x * q y else 0) ≤ A * (1/(2:ℝ)^s)

/-- For each output, either the disclosure test has small mass, or conditioning
on it preserves the entropy needed for the atom bound. -/
private theorem piece (hr : r ≤ k) (ha : 0 ≤ A) (cap : Atoms (k-r) A σ)
    (hp : Source p k) (hq : Source q k) (t : Word s) (S : Finset (Word n)) :
    (∑ x ∈ S, ∑ y, if σ (x+y) = t then p x * q y else 0) ≤
      A * (1/(2:ℝ)^s) * wt p S + 1/2^r := by
  let f (x : Word n) := ∑ y, if σ (x+y) = t then q y else 0
  suffices h : (∑ x ∈ S, p x * f x) ≤ A * (1/(2:ℝ)^s) * wt p S + 1/2^r by
    simpa only [f, mul_sum, mul_ite, mul_zero] using h
  by_cases hs : 1/(2:ℝ)^r ≤ wt p S
  · have pos : 0 < wt p S := lt_of_lt_of_le (by positivity) hs
    have h := cap _ _ (Folded.input_source hp hs (by omega))
      (Compression.source_mono hq (Nat.sub_le _ _)) t
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply (div_le_iff₀ pos).mp
    rw [← restrict_sum]
    simpa only [f, mul_sum, mul_ite, mul_zero] using h
  have low : (∑ x ∈ S, p x * f x) ≤ wt p S := by
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (hp.1 x) ?_
    refine le_trans ?_ hq.2.1.le
    refine sum_le_sum fun y _ => ?_
    split
    · exact le_rfl
    exact hq.1 y
  have nnS := nn hp.1 S
  exact (low.trans (le_of_not_ge hs)).trans (le_add_of_nonneg_left (by positivity))

private theorem left (hr : r ≤ k) (ha : 0 ≤ A) (cap : Atoms (k-r) A σ)
    (hp : Source p k) (hq : Source q k) (D : Word n → Word s → Prop) :
    (∑ x, ∑ y, if D x (σ (x+y)) then p x * q y else 0) ≤
      A * (∑ x, ∑ y, p x * q y * ∑ t, if D x t then 1/(2:ℝ)^s else 0) +
      (2:ℝ)^s * (1/2^r) := by
  have h := sum_le_sum (s := univ) fun t _ =>
    piece hr ha cap hp hq t (univ.filter fun x => D x t)
  rw [sum_add_distrib, sum_const, card_univ, TV.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (le_of_eq ?_) le_rfl))
  · symm
    simp only [sum_filter, ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single (σ (x+y))]
    · simp
    intro t ht
    simp [Ne.symm ht]
  · have total (x : Word n) (c : ℝ) : (∑ y, p x * q y * c) = p x * c := by
      rw [← sum_mul, ← mul_sum, hq.2.1, mul_one]
    simp only [total]
    simp only [wt, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
    split <;> ring

/-- Each test may inspect one complete input. The discarded mass is charged
once per answer. -/
theorem dominate_of_atoms (hr : r ≤ k) (ha : 0 ≤ A) (cap : Atoms (k-r) A σ)
    (err : (2:ℝ)^s * (1/2^r) ≤ δ) : Folded.Domination k A δ σ := by
  intro p q hp hq side lr D
  rcases lr with rfl|rfl
  · exact (left hr ha cap hp hq D).trans (add_le_add le_rfl err)
  have h := (left hr ha cap hq hp D).trans (add_le_add le_rfl err)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [add_comm x y, mul_comm (p x)]
  · congr 2
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_comm (q y) (p x)]

end PolylogExtractors.Amplify.Digest

end

/-! ## Domination from a prescribed packed answer -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower Amplify

local notation "𝔽" => ZMod 2

variable {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
    {j e f l n s k r : ℕ} {P : FoldLayout j e f l} {M : GridMixer K (deg j) e f l}
    {pack : Finset (Cuts.State (deg j)) → Word s}

theorem GridPlan.atoms (plan : GridPlan P n s k) (hs : 1 ≤ s) (eq : r*deg j = s)
    (good : M.Good (2*cutoff (deg j))) (lists : PackProperty r pack) :
    Digest.Atoms k (2^(9*s/100 : ℕ)) (fun z : Word n => pack (emptySet P M s z)) := by
  intro p q hp hq w
  obtain ⟨S,size,sub⟩ := lists w
  have ha := plan.range.width
  have spec := fine_calibration hs (by omega : 4 ≤ deg j) (plan.range.normalizer plan.high)
  have cap : S.card ≤ emptyCount s := by
    have := Nat.le_mul_of_pos_right r (by omega : 0 < deg j)
    unfold emptyCount
    omega
  have ten := ten_empty plan hs le_rfl good (Compression.source_mono hp (by omega))
      (Compression.source_mono hq (by omega)) S cap
  rw [size] at ten
  let D (x y : Word n) := pack (emptySet P M s (x+y)) = w
  have events : chance p q D ≤ 10*emptyRate (deg j) s^r + 1/2^s := by
    refine le_trans ?_ (add_le_add ten (plan.few hs eq good hp hq))
    refine le_trans ?_ (chance_add (drop_cap hp) (drop_cap hq) _ _)
    refine chance_mono (drop_cap hp) (drop_cap hq) ?_
    intro x y yes
    by_cases small : (emptySet P M s (x+y)).card < r
    · exact Or.inr small
    left
    intro i hi
    have mem := sub _ (le_of_not_gt small) yes hi
    rw [emptySet_add] at mem
    exact (mem_filter.mp mem).2
  refine le_trans ?_ (events.trans (spec.pack_cost plan.range plan.low plan.high eq))
  simp only [chance, D, mul_sum, mul_ite, mul_zero, mul_one, le_refl]

end PolylogExtractors.Mosaic

end

/-! ## The common entropy account for cells, panels and rows -/

section

namespace PolylogExtractors.Mosaic

@[expose] def gridFactor (b : ℕ) : ℕ := 100000000*(1+b+b^2+slackDen)
@[expose] def gridEntropy (b a H : ℕ) : ℕ := gridFactor b * H * a^2

variable {b a H e f l : ℕ}

theorem panel_price (hb : 25800*3^36 ≤ b) (ha : 1 ≤ a) (hw : siteBits e f l ≤ b*a) :
    panelBits a e f l ≤ b^2*a^2 := by
  rw [← mul_pow,sq]
  exact Nat.mul_le_mul ((bundle_price ha).trans (Nat.mul_le_mul_right _ hb)) hw

theorem cells_price (ha : 1 ≤ a) (hp : a ≤ H) (hw : siteBits e f l ≤ b*a) :
    3*a*walkLength a H + siteBits e f l*walkLength a H +
      (a*emptyCount H+1) + 2 ≤ (gridEntropy b a H/2/2)/2 := by
  have step := Nat.mul_le_mul_right (walkLength a H) hw
  have xa := Nat.mul_le_mul_right H (Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) a)
  have lo := Nat.le_mul_of_pos_left H ha
  unfold walkLength emptyCount at *
  unfold gridEntropy gridFactor
  ring_nf at step xa lo ⊢
  omega

private theorem panels_div {x y : ℕ} (h : 4*x ≤ y) : x+y/2/2 ≤ y/2 := by omega

theorem panels_price {r : ℕ} (hr : r ≤ b^2*a^2) :
    2*(r * emptyCount H) + a*emptyCount H + gridEntropy b a H/2/2 ≤
      gridEntropy b a H/2 := by
  apply panels_div
  apply le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (emptyCount H) hr)) _))
  have xa := Nat.mul_le_mul_right H (Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) a)
  unfold emptyCount
  unfold gridEntropy gridFactor
  ring_nf at xa ⊢
  omega

theorem rows_price (ha : 1 ≤ a) (hp : a ≤ H) (hr : panelBits a e f l ≤ b^2*a^2) :
    3*a*(4000*H) + panelBits a e f l*(4000*H) + (10*H+1) + 2 ≤ gridEntropy b a H/2 := by
  have step := Nat.mul_le_mul_right (4000*H) hr
  have xa := Nat.mul_le_mul_right H (Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) a)
  have lo := Nat.le_mul_of_pos_left H ha
  unfold gridEntropy gridFactor
  ring_nf at step xa lo ⊢
  omega

theorem thin_price (b : ℕ) (ha : slackDen ≤ a) (hp : a ≤ H) :
    thinLength a H + gridEntropy b a H/2 ≤ gridEntropy b a H := by
  have step := (fail_counts ha hp).2.1
  have lo := Nat.le_mul_of_pos_left (failCount a H) (den_pos.trans ha)
  have aux : 2*thinLength a H ≤ gridFactor b * H := by
    unfold thinLength gridFactor
    ring_nf at step lo ⊢
    omega
  have total : 2*thinLength a H ≤ gridEntropy b a H :=
    aux.trans (Nat.le_mul_of_pos_right _ (pow_pos (den_pos.trans ha) 2))
  omega

end PolylogExtractors.Mosaic

end

/-! ## Building the safety plan from proportional address and data lengths -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {n j e f l H b : ℕ} {P : FoldLayout j e f l}

structure GridShape (P : FoldLayout j e f l) (b : ℕ) : Prop where
  stride : P.stride = gridStride (deg j)
  addr : P.addr = 2*3^41
  data : P.addr ≤ P.data
  sum : P.addr + P.data ≤ b
  panel : 25800*3^36 ≤ b

theorem GridShape.bits (h : GridShape P b) : siteBits e f l ≤ b*deg j := by
  have cost := Nat.mul_le_mul_right (deg j) h.sum
  rw [add_mul,P.addr_eq,P.data_eq] at cost
  exact cost

theorem GridShape.plan (h : GridShape P b) (hr : IndexRange n (deg j)) (hb : b ≤ n)
    (h₁ : deg j ≤ H) (h₂ : H ≤ n) :
    GridPlan P n H (gridEntropy b (deg j) H) := by
  have hw := hr.width
  have ha : 1 ≤ deg j := by omega
  have p := panel_price h.panel ha h.bits
  have eq : e = 2*3^41*deg j := by rw [← h.addr, P.addr_eq]
  have len : 318*(deg j:ℝ) ≤ tagSlack*e := by rw [eq]; exact address_room _
  have more : e ≤ 2*f*l := P.addr_eq.symm.trans_le
    ((Nat.mul_le_mul_right _ h.data).trans_eq P.data_eq)
  have lens := len.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr more) (show 0 ≤ tagSlack by norm_num [tagSlack]))
  have ba {d : ℕ} := hr.budget (d := d) P.addr_eq len ((Nat.le_add_right _ _).trans
    (h.sum.trans hb))
  have bd {d : ℕ} := hr.budget (d := d) P.data_eq lens ((Nat.le_add_left _ _).trans
    (h.sum.trans hb))
  have small : 1 ≤ n^2 := by have := hr.large; exact pow_pos (by omega : 0 < n) 2
  refine ⟨hr,h₁,h₂,len,(Nat.mul_le_mul_right _ (by decide : 2 ≤ 2*3^41)).trans_eq eq.symm,
    ?_,?_,?_,?_,cells_price ha h₁ h.bits,panels_price p,rows_price ha h₁ p,
    thin_price b (by have := hr.scale; omega) h₁⟩
  · rw [h.stride]
    simpa only [one_mul] using ba le_rfl small
  · rw [h.stride]
    simpa only [one_mul] using bd le_rfl small
  · rw [h.stride]
    exact ba hr.bundle.1 hr.bundle.2
  rw [h.stride]
  exact bd hr.bundle.1 hr.bundle.2

end PolylogExtractors.Mosaic

end

/-! ## Choosing the indexing field just above the logarithmic scale -/

section

namespace PolylogExtractors.Mosaic
open Tower

@[expose] def shapePrice (l : ℕ) := 25800*3^36 + (2*3^41+2*3^42*l)

theorem run_shape {j e f l : ℕ} {P : FoldLayout j e f l}
    (stride : P.stride = gridStride (deg j)) (addr : P.addr = 2*3^41)
    (data : P.data = 2*3^42*l) (hl : 1 ≤ l) : GridShape P (shapePrice l) := by
  refine ⟨stride,addr,?_,?_,Nat.le_add_right _ _⟩
  · rw [addr,data]
    exact le_trans (by decide : 2*3^41 ≤ 2*3^42) (Nat.le_mul_of_pos_right _ hl)
  rw [addr,data]
  exact Nat.le_add_left _ _

variable {C₀ n a b : ℕ}

@[expose] def scalePrice (C₀ : ℕ) := 6*(C₀+1)

theorem width_bounds (eq : a = selectorWidth C₀ n) :
    2*(C₀*scale n) ≤ a ∧ a ≤ scalePrice C₀*scale n := by
  have hp : 1 ≤ scale n := by unfold scale; omega
  rw [eq]
  refine ⟨Tower.large _, (Tower.small _).trans ?_⟩
  rw [scalePrice,mul_assoc,add_mul,one_mul]
  omega

theorem width_reserve (eq : a = selectorWidth C₀ n) (h : 10*slackDen ≤ C₀)
    (hn : a ≤ n) : IndexRange n a ∧ C₀ ≤ n := by
  have hp : 1 ≤ scale n := by unfold scale; omega
  have ge := (width_bounds eq).1
  have hi := Nat.le_mul_of_pos_right C₀ hp
  have large : 100000 ≤ n := by unfold slackDen at h; omega
  refine ⟨⟨large, by omega, hn, ?_⟩, by omega⟩
  have base : n ≤ 2^scale n :=
    (show n ≤ 2*n by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) (2*n)).trans
      (Nat.pow_le_pow_right (by decide) (by unfold scale; omega)))
  apply (Nat.pow_le_pow_left base 20).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le den_pos).mpr
  have step := Nat.mul_le_mul_right (scale n) h
  rw [show scale n * 20 * slackDen = 2 * (10*slackDen*scale n) by ring]
  omega

end PolylogExtractors.Mosaic

end

/-! ## Public entropy cost of the row selector -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower Amplify

local notation "𝔽" => ZMod 2

variable {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
    {j e f l n s b C₀ k r : ℕ} {P : FoldLayout j e f l} {M : GridMixer K (deg j) e f l}
    {pack : Finset (Cuts.State (deg j)) → Word s}

@[expose] def selectEntropy (b C₀ : ℕ) := gridFactor b*scalePrice C₀^2+3

private theorem entropy_range {p : Word n → ℝ} (hp : Source p k) : k ≤ n := by
  have high := sum_le_sum (s := univ) (fun x _ => hp.2.2 x)
  rw [hp.2.1,sum_const,nsmul_eq_mul,card_univ,TV.card,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at high
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp high

theorem price_scale {a : ℕ} (b s : ℕ) (eq : a = selectorWidth C₀ n) :
    gridEntropy b a s + 3*s ≤ selectEntropy b C₀*s*scale n^2 := by
  have hp : 1 ≤ scale n := by unfold scale; omega
  rw [selectEntropy,add_mul,add_mul]
  refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < scale n from hp) 2))
  apply (Nat.mul_le_mul_left (gridFactor b*s) (Nat.pow_le_pow_left (width_bounds eq).2 2)).trans
  exact le_of_eq (by ring)

theorem packing_dom (hb : b ≤ C₀) (hc : 10*slackDen ≤ C₀) (shape : GridShape P b)
    (eq : deg j = selectorWidth C₀ n) (hs : deg j ≤ s) (size : r*deg j = s)
    (good : M.Good (2*cutoff (deg j)))
    (lists : r ≤ 2^deg j → PackProperty r pack)
    (σ : Word n → Word s)
    (act : selectEntropy b C₀*s*scale n^2 ≤ n → ∀ z, σ z = pack (emptySet P M s z)) :
    SelectorDomination (selectEntropy b C₀) σ := by
  let k := selectEntropy b C₀*s*scale n^2
  by_cases live : k ≤ n
  · have price := price_scale b s eq
    have fit : s ≤ n := by change gridEntropy b (deg j) s + 3*s ≤ k at price; omega
    obtain ⟨hr,lo⟩ := width_reserve eq hc (hs.trans fit)
    have pos : 1 ≤ s := by have := hr.width; omega
    have plan := shape.plan hr (hb.trans lo) hs fit
    have cap := plan.atoms pos size good (lists (by have := plan.enough size; omega))
    rw [show σ = (fun z => pack (emptySet P M s z)) from funext (act live)]
    change Folded.Domination k (2^(9*s/100:ℕ)) (1/2^(2*s))
      (fun z : Word n => pack (emptySet P M s z))
    apply Digest.dominate_of_atoms (r := 3*s) (by omega) (by positivity)
    · exact fun _ _ hp hq => cap _ _ (Compression.source_mono hp (by omega)) (Compression.source_mono hq (by omega))
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  intro p q hp
  exact (live (entropy_range hp)).elim

end PolylogExtractors.Mosaic

end
