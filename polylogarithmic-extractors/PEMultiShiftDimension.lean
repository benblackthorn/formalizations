module

public import PEMultiShiftDirection

public section
noncomputable section

/-! # Replacing separate bounded averages one coordinate at a time -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {Ω ι X : Type}

theorem prod_replace (I : Finset ι) {f g : ι → ℝ} (hf : Weight f) (hg : Weight g) :
    |(∏ i ∈ I, f i) - ∏ i ∈ I, g i| ≤ ∑ i ∈ I, |f i - g i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have h : |∏ i ∈ I, f i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
    refine (abs_sub_le _ (g i * ∏ i ∈ I, f i) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

variable [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]

theorem avg_cost {δ : ℝ} {f g : Ω → ℝ} (h : ∀ x, |f x - g x| ≤ δ) :
    |avg f - avg g| ≤ δ := by
  rw [← Avg.sub]
  exact (Avg.abs_le _).trans (Avg.le h)

theorem mean_replace (I : Finset ι) {δ : ℝ} {f : Ω → X → ι → ℝ} {g : ι → ℝ}
    (hf : ∀ z x, Weight (f z x)) (hg : Weight g)
    (h : ∀ i, avg (fun z => avg fun x => |f z x i - g i|) ≤ δ) :
    |avg (fun z => avg fun x => ∏ i ∈ I, f z x i) - ∏ i ∈ I, g i| ≤ I.card * δ := by
  let e (z : Ω) (x : X) := (∏ i ∈ I, f z x i) - ∏ i ∈ I, g i
  have eq : avg (fun z => avg (e z)) =
      avg (fun z => avg fun x => ∏ i ∈ I, f z x i) - ∏ i ∈ I, g i := by
    simp only [e, Avg.sub, Avg.const]
  rw [← eq]
  refine (Avg.abs_le _).trans ?_
  have a (z) : |avg (e z)| ≤ avg (fun x => ∑ i ∈ I, |f z x i - g i|) :=
    (Avg.abs_le _).trans (Avg.mono fun x => prod_replace I (hf z x) hg)
  refine (Avg.mono a).trans ?_
  simp only [Avg.sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := I) fun i _ => h i

end PolylogExtractors.MultiShift

end

/-! ## The accumulated error of the line averages -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

theorem add_reciprocals {a b d : ℕ} (ha : d+1 ≤ a) (hb : d+1 ≤ b) :
    (1:ℝ)/2^a + 1/2^b ≤ 1/2^d := by
  refine (add_le_add (Vary.cheaper ha) (Vary.cheaper hb)).trans ?_
  rw [pow_succ, ← add_div]
  exact le_of_eq (by ring)

namespace Plan

variable {p : Plan} {m : ℕ} {ι : Type}

@[expose] def beam (p : Plan) (m : ℕ) (r : Word (p.v+p.v)) (u : K p.J) : Word m :=
  p.proj m u (shift p.vIndex (p.padded m) r)

theorem line_cost (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    {I : Finset ι} (hc : I.card ≤ 2^p.t)
    {f : ι → Word m → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun r => avg fun c => ∏ i ∈ I, avg fun u => f i (c + p.beam m r u)) -
      ∏ i ∈ I, avg (f i)| ≤ 1/2^(50*p.A) := by
  have H (a : Word m) (ha : a ≠ 0) :
      avg (fun r => avg (fun u => phase a (p.beam m r u)) ^ 2) ≤ ((1:ℝ)/2^(90*p.A))^2 := by
    refine (line_square hm hL ha).trans ?_
    rw [div_pow, one_pow, ← pow_mul]
    have := hp.pos
    have := p.L_low
    exact add_reciprocals (by omega) (by omega)
  refine (mean_replace I (δ := 1/2^(90*p.A))
    (f := fun r c i => avg fun u => f i (c+p.beam m r u)) (g := fun i => avg (f i))
    (fun r c i => abs_mean fun _ => hf i _) (fun i => abs_mean (hf i))
    (fun i => drift_abs_avg (p.beam m) H (by positivity) (hf i))).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : I.card*2^(50*p.A) ≤ 2^(90*p.A) := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add]
    have := hp.scales
    have := Nat.lt_two_pow_self (n := p.t)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Absorbing the index and scale counts -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open MultiShift
variable {p : Plan}

theorem consume {u v d : ℕ} (hd : d+u ≤ v) :
    (2:ℝ)^u * (1/2^v) ≤ 1/2^d := by
  refine le_trans (mul_le_mul_of_nonneg_left (Vary.cheaper hd) (by positivity)) ?_
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem few (hp : p.Valid) : 2^p.t ≤ 2^p.A := by
  have ha := hp.pos
  have h (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ]
      by_cases hk : k = 0
      · subst k; decide
      omega
  exact hp.scales.trans (h p.A)

theorem cost (hp : p.Valid) {s d v : ℕ} (hs : s ≤ 2^p.t) (hd : d+2*p.A ≤ v) :
    (s:ℝ)^2 * (1/2^v) ≤ 1/2^d := by
  refine le_trans ?_ (consume hd)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.mul_comm 2, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs.trans (few hp)) _

theorem streams (hp : p.Valid) {s : ℕ} (hs : s ≤ 2^p.t) :
    (p.t:ℝ) * ((s:ℝ)^2 * (1/2^(256*p.A))) ≤ 1/2^(100*p.A) := by
  have ht : p.t ≤ 2^p.A := (Nat.lt_two_pow_self (n := p.t)).le.trans (few hp)
  refine le_trans ?_ (consume (by omega : 100*p.A+p.A ≤ 200*p.A))
  exact mul_le_mul (by exact_mod_cast ht) (cost hp hs (by omega))
    (by positivity) (by positivity)

end PolylogExtractors.Matched

end

/-! ## Resampling a block while retaining all disjoint blocks -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {D w s v k : ℕ}

/-- Extend by zero outside the block starting at s. -/
@[expose] def put (D s : ℕ) (y : Word w) : Word D :=
  fun i => if s ≤ i.val then digit y (i.val-s) else 0

theorem read_put (h : s+w ≤ D) (y : Word w) :
    window w s (put D s y) = y := by
  funext i
  rw [window,digit,dite_eq_left (show s+i.val < D by omega)]
  simp [put, Window.get]

theorem disjoint_put (h : k+v ≤ s ∨ s+w ≤ k) (x : Word D) (y : Word w) :
    window v k (x + put D s y) = window v k x := by
  suffices window v k (put D s y) = 0 by rw [Window.add, this, add_zero]
  funext i
  simp only [window, digit, put, Pi.zero_apply]
  split
  · split
    · rw [dite_eq_right (by omega)]
    · rfl
  · rfl

theorem resample (h : s+w ≤ D) (F : Word D → Word w → ℝ)
    (hF : ∀ x y z, F (x+put D s (w := w) y) z = F x z) :
    avg (fun x => F x (window w s x)) = avg (fun x => avg (F x)) := by
  calc
    _ = avg (fun y : Word w => avg fun x =>
        F (x+put D s y) (window w s (x+put D s y))) := by
      rw [← Avg.const (X := Word w) (avg (fun x => F x (window w s x)))]
      exact Avg.cong fun y => (translate (fun x => F x (window w s x)) _).symm
    _ = _ := by
      rw [Avg.interchange]
      refine Avg.cong fun x => ?_
      simp only [Window.add, read_put h, hF]
      exact Avg.reindex (Equiv.addLeft _) (F x)

end PolylogExtractors.MultiShift

end

/-! ## A common translate and a sequence of disjoint seed blocks -/

section

namespace PolylogExtractors.MultiShift
open Finset

/-- Common interface for the interpolation and quotient constructions. -/
structure Seeds (p : Plan) (D : ℕ) (ι : Type) where
  width : ℕ → ℕ
  start : ℕ → ℕ
  seed : (j : ℕ) → Word (width j) → ι → Word (p.s j+p.s j)
  fit : ∀ j, j < p.t → start j + width j ≤ D
  sep : ∀ i j, i < j → start i + width i ≤ start j

namespace Seeds

variable {D m : ℕ} {p : Plan} {ι : Type} (Y : Seeds p D ι)

/-- At each scale we compare only as many tests as the arity of that scale. -/
@[expose] def Sound (I : Finset ι) : Prop :=
  ∀ j, j < p.t → ∀ U ⊆ I, U.card ≤ arity j →
    Good U (Y.seed j) (1/2^(200*p.A))

@[expose] def moves (k m : ℕ) (x : Word D) (i : ι) : Word m :=
  ∑ j : Fin k, shift (p.sIndex j.val) m
    (Y.seed j.val (window (Y.width j.val) (Y.start j.val) x) i)

@[expose] def sample (k : ℕ) (x : Word D × Word m) (i : ι) : Word m :=
  x.2 + Y.moves k m x.1 i

theorem sample_next (j : ℕ) (x : Word D × Word m) (i : ι) :
    Y.sample (j+1) x i = Y.sample j x i +
      shift (p.sIndex j) m (Y.seed j (window (Y.width j) (Y.start j) x.1) i) := by
  simp only [sample, moves, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_assoc]

theorem sample_fixed (j : ℕ) (x : Word D) (y : Word (Y.width j)) (u : Word m) (i : ι) :
    Y.sample j (x + put D (Y.start j) y,u) i = Y.sample j (x,u) i := by
  unfold sample moves
  congr 1
  refine sum_congr rfl fun a _ => ?_
  exact congrArg (fun z => shift (p.sIndex a.val) m (Y.seed a.val z i))
    (disjoint_put (.inl (Y.sep _ _ a.isLt)) x y)

theorem restart {j : ℕ} (hj : j < p.t) (S : Finset ι) (f : ι → Word m → ℝ) :
    avg (fun x => ∏ i ∈ S, f i (Y.sample (j+1) x i)) =
    avg (fun x => avg fun y => ∏ i ∈ S,
      f i (Y.sample j x i + shift (p.sIndex j) m (Y.seed j y i))) := by
  let F (x : Word D) (y : Word (Y.width j)) :=
    avg fun u : Word m => ∏ i ∈ S,
      f i (Y.sample j (x,u) i + shift (p.sIndex j) m (Y.seed j y i))
  have H := resample (Y.fit j hj) F (by
    intro x y z
    simp only [F, Y.sample_fixed])
  rw [Avg.product, Avg.product]
  simp only [sample_next]
  refine H.trans (Avg.cong fun x => ?_)
  exact Avg.interchange _

end Seeds

end PolylogExtractors.MultiShift

end

/-! ## Disjoint windows of field elements and of addresses -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem a_succ (j : ℕ) : p.aStart (j+1) = p.aStart j + p.aSize j := by
  simp only [aStart, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_assoc]

theorem a_mono : Monotone p.aStart :=
  monotone_nat_of_le_succ fun j => by rw [p.a_succ]; exact Nat.le_add_right _ _

theorem a_sep (i j : ℕ) (h : i < j) : p.aStart i + p.aSize i ≤ p.aStart j :=
  (p.a_succ i).symm.le.trans (p.a_mono h)

theorem z_succ (j : ℕ) : p.zStart (j+1) = p.zStart j + p.eSize j := by
  simp only [zStart, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_assoc]

theorem z_mono : Monotone p.zStart :=
  monotone_nat_of_le_succ fun j => by rw [p.z_succ]; exact Nat.le_add_right _ _

theorem z_sep (i j : ℕ) (h : i < j) : p.zStart i + p.eSize i ≤ p.zStart j :=
  (p.z_succ i).symm.le.trans (p.z_mono h)

variable {ι : Type}

/-- The address specifies interpolation coefficients for the two seeds. -/
@[expose] def interpolation (i : ι → Word p.b) : Seeds p p.addr ι where
  width := p.aSize
  start := p.aStart
  seed j z a := p.keys j (i a) z
  fit j hj := p.a_sep j p.t hj
  sep := p.a_sep

/-- All prefixes use the same field element, translated by their offsets. -/
@[expose] def ratios (β : ι → K p.J) : Seeds p p.L ι where
  width := p.eSize
  start := p.zStart
  seed j z a := quotient (p.eIndex j) (p.s j+p.s j)
    (z + window (p.eSize j) (p.zStart j) (p.encode (β a)))
  fit j hj := (p.z_sep j p.t hj).trans p.z_bound
  sep := p.z_sep

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Field dimension and the coordinate projections used in prefix tests -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem L_scales : 256*p.A*p.t ≤ p.L := by
  have h (i : Fin p.t) : 256*p.A ≤ p.eSize i.val := by
    have := p.z_low i.val
    unfold eSize
    omega
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] at hs
  exact (hs.trans (Nat.le_add_left _ p.d)).trans p.z_bound

theorem zCoord_add (j : ℕ) (x y : K p.J) :
    p.zCoord j (x+y) = p.zCoord j x + p.zCoord j y := by
  simp only [zCoord, map_add, Window.add]

theorem zCoord_onto {j : ℕ} (hj : j < p.t) : Function.Surjective (p.zCoord j) := by
  have hf := (p.z_sep j p.t hj).trans p.z_bound
  unfold eSize at hf
  intro y
  let w := put p.L (p.zStart j) (bits (p.eIndex j) y)
  refine ⟨p.decode w, ?_⟩
  have e : p.encode (p.decode w) = w := LinearEquiv.apply_symm_apply _ _
  rw [zCoord, e]
  have h : p.zStart j + p.e j ≤ p.L := by omega
  exact (congrArg (bits (p.eIndex j)).symm (read_put h (bits _ y))).trans
    (LinearEquiv.symm_apply_apply _ _)

theorem direction_zero_block {m j : ℕ} (hj : (j+1)*p.L ≤ m) :
    Function.Surjective (window (n := p.padded m) p.L (j*p.L)) := by
  rw [Nat.succ_mul] at hj
  exact fun x => ⟨_, read_put (hj.trans (p.padded_bounds m).1) x⟩

end Plan

end PolylogExtractors.MultiShift

end
