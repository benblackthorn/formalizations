module

public import PEArcProofRowsLift
public import PEJointRankPairs
import Mathlib.FieldTheory.Finiteness
import PEVaryRowCombine

public section
noncomputable section

/-! # The rate seed and comparison with a selected row first -/

section

namespace PolylogExtractors.Vary.Wide

open Compression Directions Rate

variable {u : Adviser} (w : Wide u)

/-- Family of L binary linear maps from n input bits to m projected bits. -/
abbrev Maps := Fin w.L → Lin w.p.n w.m

/-- Compress the projection but evaluate the name on the whole tagged word. -/
@[expose] def answer (M : w.Maps) (v : Fin w.L) (x : Word w.p.n) : Word w.p.d :=
  reply w.job.j (u.G w.job.request) (tag v x) (compress w.i w.job.l (M v x))

/-- Sum all rows, independently of the two sources and all changes. -/
@[expose] def eval (M : w.Maps) (x : Word w.p.n) : Word w.p.d :=
  ∑ v, w.answer M v x

variable {b r : ℕ} (M : w.Maps) (e : Marks b ≃ Fin w.L × Marks r)
  (f g : Changes w.p.n r)

/-- Reindex the row and change pairs. For the contrast, keep an unchanged pair
    in the distinguished slot. -/
@[expose] def labels :=
  Thick.products w.i w.job.l
    (projected M e (fun i x => side f x i))
    (projected M e (fun i y => side g y i))

theorem block_answer (x y : Word w.p.n) (i : Marks b) :
    reply w.job.j (u.G w.job.request) (left e f x i + right e g y i)
      (Replace.block i (w.labels M e f g x y)) =
    w.answer M (e i).1 (sums f g x y (e i).2) := by
  simp only [left,right,tag_add,labels,Thick.products,Replace.table,Replace.block_batch,
    projected,answer,sums,Pi.add_apply,map_add]
  rfl

theorem row_contrast (he : (e none).2 = none) (T : Event r w.p.d) (x y : Word w.p.n) :
    contrast (liftEvent e T) (fun i => reply w.job.j (u.G w.job.request)
      (left e f x i + right e g y i) (Replace.block i (w.labels M e f g x y))) =
    contrast T (fun i => w.eval M (sums f g x y i)) := by
  rw [contrast_lift e he]
  apply congrArg (contrast T)
  funext i
  apply Finset.sum_congr rfl
  intro v _
  exact (w.block_answer M e f g x y (e.symm (v,i))).trans (by rw [Equiv.apply_symm_apply])

end PolylogExtractors.Vary.Wide

end

/-! ## Separate slope parameters for the original word and the full changed tuple -/

section

namespace PolylogExtractors.Vary.Wide

open Thick
variable {u : Adviser} (w : Wide u)

/-- Rank margin reserved to exclude sums of exceptional frequencies in the selected row. -/
abbrev gap := gapSize u.c w.t w.D w.m
/-- Label entropy threshold for the comparison across all rows and changes. -/
abbrev K := threshold u.c w.t w.D w.m
/-- Exponent e guaranteeing twice the comparison dimension is at most 2ᵉK. -/
abbrev e := exponent u.c w.t w.D

theorem gapBound : 20*w.D*w.gap ≤ w.m/5 := by
  have a := gap_fits u.c w.t w.D w.m
  unfold gap
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc] at a
  omega

theorem room {b r N : ℕ} (h : b+1 ≤ w.t) (hr : r ≤ w.p.R) (hn : N ≤ Thick.width r w.p.n) :
    Room (Thick.width b w.job.l) N w.job.J w.gap w.job.h (w.t*w.D)
      (4096*(w.p.ρ+1)) w.K w.e := by
  apply w.job.numeric.make_room w.job.bounds h
  apply hn.trans
  rw [Thick.width,Compression.count,Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.succ_le_succ hr).trans w.words_le) w.width

private theorem cost {S N : ℕ} (hs : 1 ≤ S) (h : N ≤ S*w.p.k) :
    (1/(20*(S:ℝ))) * N + w.job.h ≤ (w.p.k:ℝ)/2 := by
  have scaled : (N:ℝ) ≤ (S:ℝ)*w.p.k := by exact_mod_cast h
  have small : (20:ℝ)*w.job.h ≤ w.p.k := by
    have a := w.hsmall
    exact_mod_cast (show 20*w.job.h ≤ w.p.k by omega)
  have step : (1/(20*(S:ℝ)))*N ≤ (w.p.k:ℝ)/20 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact scaled.trans_eq (by ring)
  have hk : 0 ≤ (w.p.k:ℝ) := by positivity
  linarith only [small,step,hk]

theorem first_cost :
    (1/(20*(w.D:ℝ)))*(Thick.width 0 w.p.n : ℝ) + w.job.h ≤ (w.p.k:ℝ)/2 := by
  refine w.cost w.slope ?_
  rw [Thick.width, Compression.count, show 0+1 = 1 from rfl,one_mul]
  exact w.ratio

theorem second_cost {r : ℕ} (hr : r ≤ w.p.R) :
    (1/(20*((w.t*w.D : ℕ):ℝ)))*(Thick.width r w.p.n : ℝ) + w.job.h ≤ (w.p.k:ℝ)/2 := by
  refine w.cost (Nat.mul_pos w.count w.slope) ?_
  rw [Thick.width,Compression.count,Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.succ_le_succ hr).trans w.words_le) w.ratio

end PolylogExtractors.Vary.Wide

end

/-! ## Tag bits and total error on the list of rows -/

section

namespace PolylogExtractors.Vary.Wide

variable {u : Adviser} (w : Wide u)

/-- Input bit length after appending enough bits to identify one of L rows. -/
abbrev tagWidth := w.p.n + Nat.clog 2 w.L
/-- Tagged name and comparison errors for b rivals plus a 2^(−h) allowance. -/
abbrev δ (b : ℕ) := price b w.tagWidth w.job.j + (localCost b w.job.j w.job.h + 1/2^w.job.h)

theorem δ_nonneg (b : ℕ) : 0 ≤ w.δ b := by
  unfold δ price localCost
  positivity

theorem final_cost {b : ℕ} (hb : b+1 ≤ w.t) :
    w.δ b + 1/2^w.job.h + 1/2^w.job.h ≤ 1/2^w.p.a := by
  have ht : w.t ≤ w.p.n := w.job.limit
  have hw : w.tagWidth ≤ 2*w.p.n := by
    have hl : Nat.clog 2 w.L ≤ w.p.n := Nat.clog_le_of_le_pow
      (w.rows_le.trans (Nat.lt_two_pow_self (n := w.p.n)).le)
    unfold tagWidth
    omega
  have hp : scale w.p.n + scale w.p.n + (w.p.a+5) ≤ w.job.b := w.job.key_lower.2.2
  have h := charges (v := 0) (by omega : b ≤ 2*w.p.n) hw hp w.count (Nat.zero_le _)
    w.job.bounds.start
  rw [pow_zero,one_mul,pieceCost] at h
  refine le_trans (le_of_eq ?_) (le_trans (le_add_of_nonneg_right (by positivity)) h)
  unfold δ
  ring

end PolylogExtractors.Vary.Wide

end

/-! ## The selected row works for every nonzero frequency -/

section

namespace PolylogExtractors.Directions

open Tower
open Module (finrank)
local notation "𝔽" => ZMod 2

variable {n i k r s t l : ℕ} {ι : Type}
  {P : Fin r → Lin n (deg i + deg i)} {M : ι → Lin n (deg i + deg i)}

/-- When the selected row is put first, its cross-rank bound transfers
    unchanged to the tuple on a pulled-back frequency. -/
theorem joint_row_cross (h : DirectionList k P)
    (hbase : ∀ j, ∃ a, M a = P j) (hpairs : ∀ j u, j < u → ∃ a, M a = P j + P u)
    (L : Lin s n) (R : Lin t n)
    (hl : k ≤ 2*finrank 𝔽 L.range) (hr : k ≤ 2*finrank 𝔽 R.range) (hℓ : l ≤ deg i) :
    ∃ a, ∀ (b : ℕ) (A : Lin s (Thick.width b (deg i + deg i)))
      (B : Lin t (Thick.width b (deg i + deg i))),
      (Thick.original b _).comp A = (M a).comp L →
      (Thick.original b _).comp B = (M a).comp R →
      ∀ ξ : Word l, ξ ≠ 0 →
      deg i + deg i ≤ 5*Thick.rank
        (Thick.cross i l b A B (Flat.transpose (Thick.original b l) ξ)) := by
  obtain ⟨a, ha⟩ := joint_row_comp h hbase hpairs L R hl hr
  refine ⟨a, fun b A B hA hB ξ hξ => ?_⟩
  have gain := Thick.rank_cross A B hξ hℓ
  rw [hA, hB] at gain
  omega

end PolylogExtractors.Directions

end

/-! ## The label guarantee on the spread first-side input of the rate branch -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Module (finrank)
local notation "𝔽" => ZMod 2
variable {X : Type} [Fintype X] {μ : X → ℝ} {s k g T : ℕ} {a : X → Word s}

theorem cosets_of_spread (ha : Spread μ a (1/(20*(T:ℝ)))) (ht : 1 ≤ T)
    (cost : 20*T*g ≤ k) : Cosets μ a k g := by
  intro H hs w
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  refine (ha H.toAddSubgroup w).trans ?_
  have card : Nat.card H.toAddSubgroup = 2^finrank 𝔽 H := by
    change Nat.card H = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]
  rw [card,Nat.cast_pow,Nat.cast_ofNat, ← Real.rpow_natCast (2:ℝ),
    ← Real.rpow_natCast (2:ℝ) s, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), one_div ((2:ℝ)^g),
    ← Real.rpow_natCast (2:ℝ) g, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  have le : 20*(T:ℝ)*g + finrank 𝔽 H ≤ s := by
    exact_mod_cast (Nat.add_le_add_right cost _).trans hs
  linarith only [le]

end PolylogExtractors.Vary

end

/-! ## Select one row before testing any frequency of the comparison -/

section

namespace PolylogExtractors.Vary

open Directions Thick Compression Tower
variable {n r i l b L k g D T : ℕ}
  {μ ν : Word n → ℝ} {f h : Changes n r}

/-- Singleton tuple containing the original input with no changes. -/
abbrev firstOnly (n : ℕ) : Marks 0 → Word n → Word n := fun _ => id
/-- Index the original input and its separate changes by their marks. -/
abbrev tuple {n r : ℕ} (f : Changes n r) := fun (j : Marks r) x => side f x j

/-- Only the distinguished member of the first-side tuple has to be affine.
Every right-side label must be affine in a common source. -/
@[expose] def Selected (μ ν : Word n → ℝ) (M : Fin L → Lin n (deg i + deg i))
    (e : Marks b ≃ Fin L × Marks r) (f h : Changes n r) (l g T : ℕ) :=
  ∃ (s t : ℕ) (_ : t ≤ width r n) (P : Lin s (deg i + deg i))
    (R : Lin t (width b (deg i + deg i))) (c : Word (deg i+deg i))
    (z : Word (width b (deg i+deg i))) (u : Word n → Word s) (v : Word n → Word t),
    Cosets μ u ((deg i+deg i)/5) g ∧ Spread ν v (1/(20*(T:ℝ))) ∧
    (∀ x, 0 < μ x → projected M e (tuple f) none x = c + P (u x)) ∧
    (∀ y, 0 < ν y → packed (projected M e (tuple h)) y = z + R (v y)) ∧
    ∀ ξ : Word l, ξ ≠ 0 → (deg i+deg i)/5 ≤ Thick.rank
      (cross i l b (copies b P) R (Flat.transpose (original b l) ξ))

theorem selected {M : Fin L → Lin n (deg i + deg i)}
    (cover : CoversPairs k M) (hb : b+1 = L*(r+1))
    (hℓ : l ≤ deg i) (hd : 1 ≤ D) (cost : 20*D*g ≤ (deg i+deg i)/5)
    (p : RateRetains μ (firstOnly n) (1/(20*(D:ℝ))) k)
    (q : RateRetains ν (tuple h) (1/(20*(T:ℝ))) k) :
    ∃ e : Marks b ≃ Fin L × Marks r, (e none).2 = none ∧ Selected μ ν M e f h l g T := by
  obtain ⟨_,s,_,A,c,u,ha,hu,hl⟩ := p
  obtain ⟨_,t,ht,B,z,v,hb',hv,hr⟩ := q
  obtain ⟨_,P,good,h₁,h₂⟩ := cover
  obtain ⟨j,hj⟩ := joint_row_cross good h₁ h₂ _ _ hl hr hℓ
  obtain ⟨e,he⟩ := row_order j (by rw [Fintype.card_fin]; exact hb :
    b+1 = Fintype.card (Fin L)*(r+1))
  let A' := (M j).comp ((original 0 n).comp A)
  let B' := (rowMap M e).comp B
  refine ⟨e,by rw [he],s,t,ht,A',B',M j (original 0 n c),rowMap M e z,u,v,
    cosets_of_spread hu hd cost,hv,?_,projected_affine M e hb',?_⟩
  · intro x hx
    have eq := congrArg (original 0 n) (ha x hx)
    rw [map_add] at eq
    have hx' : original 0 n (packed (firstOnly n) x) = x :=
      Replace.block_batch (fun j => firstOnly n j x) none
    rw [hx'] at eq
    rw [projected,he]
    change M j x = _
    exact (congrArg (M j) eq).trans (map_add _ _ _)
  intro ξ hξ
  have z' := hj b (copies b A') B' (copy_original _ _) (rowMap_original M e he B) ξ hξ
  omega

end PolylogExtractors.Vary

end

/-! ## Moving the mass-proportional error outside a normalized piece -/

section

namespace PolylogExtractors.Vary

open Finset

theorem uncharge {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {ε ζ : ℝ} {A M : X → Y → ℝ}
    (p : Source μ 0) (q : Source ν 0) (cap : ∀ x y, M x y ≤ 1) (pos : 0 ≤ ε)
    (h : (∑ x, ∑ y, μ x * ν y * (A x y - M x y * ε)) ≤ ζ) :
    (∑ x, ∑ y, μ x * ν y * A x y) ≤ ε + ζ := by
  have fee : (∑ x, ∑ y, μ x * ν y * (M x y * ε)) ≤ ε := by
    calc
      _ ≤ ∑ x, ∑ y, μ x * ν y * ε := sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pos (cap x y)) (mul_nonneg (p.1 x) (q.1 y))
      _ = ε := by simp only [← sum_mul, ← mul_sum, q.2.1, p.2.1, mul_one, one_mul]
  simp only [mul_sub,sum_sub_distrib] at h
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add_left fee _)

end PolylogExtractors.Vary

end

/-! ## Application of the variable-row comparison on a selected direction -/

section

open Classical
namespace PolylogExtractors.Vary.Wide

open Compression Directions Finset Rate
variable {u : Adviser} (w : Wide u)
variable {b r : ℕ} {μ ν ω : Word w.p.n → ℝ} {F : Word w.p.n → Word w.p.n → ℝ}

theorem score_piece (M : w.Maps) (f g : Changes w.p.n r)
    (p : Source μ 0) (q : Source ν 0)
    (test : ProductTest F w.p.ρ (precision w.p) (w.p.R+1)) (hw : Weight ω)
    (hr : r ≤ w.p.R) (e : Marks b ≃ Fin w.L × Marks r) (he : (e none).2 = none)
    (hb : b+1 ≤ w.t) (sel : Selected μ ν M e f g w.job.l w.gap (w.t*w.D))
    (T : Word w.p.n → Event r w.p.d) :
    (∑ x, ∑ y, μ x*ν y*actual f g F ω T (w.eval M) x y) ≤ w.δ b := by
  obtain ⟨s,t,ht,P,R,c,z,U,V,caps,sv,aff,eq,rank⟩ := sel
  have sign (x y) : |F x y * ind (distinct f g x y)| ≤ ind (distinct f g x y) := by
    rw [abs_mul, abs_of_nonneg (unit _).1,test.unit x y, one_mul]
  have dist (x y) (h : 0 < ind (distinct f g x y)) :=
    separated e he (x := x) (y := y) (f := f) (g := g)
      (by by_contra hn; simp [ind, hn] at h)
  have hr' := ((Nat.succ_le_succ hr).trans w.words_le).trans w.total_le
  have hp : 1 ≤ precision w.p := by unfold precision scale; omega
  obtain ⟨hA,hM⟩ := plain_profiles hr' hp w.minimum test f g
  have comp := projected_piece (i := w.i) (j := w.job.j)
    (f := projected M e (tuple f)) (w := projected M e (tuple g))
    (a := left e f) (b := right e g) (w.room hb hr ht)
    p q caps sv aff eq rank (w.job.controls hb) w.job.bounds.one w.job.bounds.initial
    hA hM hw sign dist (fun y => liftEvent e (T y))
  have pos : 0 ≤ price b w.tagWidth w.job.j := by unfold price; positivity
  refine uncharge (M := fun x y => ind (distinct f g x y)) p q
    (fun x y => (unit _).2) pos (le_trans (le_of_eq ?_) comp)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have eq' : Vary.score w.job.j (u.G w.job.request) (liftEvent e (T y))
      (left e f x + right e g y) (w.labels M e f g x y) =
      contrast (T y) (fun i => w.eval M (sums f g x y i)) := w.row_contrast M e f g he _ _ _
  erw [eq']
  unfold tagWidth
  by_cases h : distinct f g x y <;> simp only [actual,h,ind,↓reduceIte] <;> ring

end PolylogExtractors.Vary.Wide

end

/-! ## Peeling two tuples of unequal lengths at their own slope parameters -/

section

open Classical
namespace PolylogExtractors.Vary

open Finset Boxes Compression Directions

variable {n a r k h : ℕ} {α β δ : ℝ} {μ ν : Word n → ℝ}
  {f : Marks a → Word n → Word n} {g : Marks r → Word n → Word n}

/-- Select rows only after both sides have been decomposed. Each side
    loses at most 2^(-h) of its original probability mass. -/
theorem two (p : Source μ k) (q : Source ν k)
    (hf : f none = id) (hg : g none = id) (pos : 0 < α) (pos' : 0 < β)
    (cost : α*(Thick.width a n : ℝ) + h ≤ (k:ℝ)/2)
    (cost' : β*(Thick.width r n : ℝ) + h ≤ (k:ℝ)/2) (d : 0 ≤ δ)
    (G : Word n → Word n → ℝ) (top : ∀ x y, G x y ≤ 1)
    (test : ∀ P Q, RateRetains P f α k → RateRetains Q g β k →
      ∑ x, ∑ y, P x * Q y * G x y ≤ δ) :
    (∑ x, ∑ y, μ x * ν y * G x y) ≤ δ + 1/2^h + 1/2^h := by
  have step (P : Word n → ℝ) (hP : RateRetains P f α k) :
      (∑ x, P x * ∑ y, ν y * G x y) ≤ δ + 1/2^h := by
    have cap (y) : (∑ x, P x * G x y) ≤ 1 :=
      (sum_le_sum fun x _ => mul_le_of_le_one_right (hP.1.1 x) (top x y)).trans_eq hP.1.2.1
    have z := rate_peel q hg pos' cost' d _ cap (by
      intro Q hQ
      simp only [mul_sum]
      rw [sum_comm]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using test P Q hP hQ) univ
    rw [wt, q.2.1, one_mul] at z
    simp only [mul_sum] at z ⊢
    rw [sum_comm] at z
    simpa only [mul_left_comm, mul_comm] using z
  have cap (x) : (∑ y, ν y * G x y) ≤ 1 :=
    (sum_le_sum fun y _ => mul_le_of_le_one_right (q.1 y) (top x y)).trans_eq q.2.1
  have d' : 0 ≤ δ + 1/(2:ℝ)^h := by positivity
  have a := rate_peel p hf pos cost d' _ cap step univ
  rw [wt, p.2.1, one_mul] at a
  simpa only [mul_sum, mul_assoc] using a

end PolylogExtractors.Vary

end
