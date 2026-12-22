module

public import PEExactGridNumerator
import Mathlib.Algebra.Order.Floor.Semifield

public section
noncomputable section

/-! # Counting the initial-interval hits along one row -/

section

namespace PolylogExtractors.Mosaic
open Classical Finset

private theorem count_numeric {a s : ℕ} (i : Cuts.State a)
    (w : Row (Cuts.State a) (3*a)) :
    (∑ k, if number (w k) < numerator a s then 1 else 0) = rowCount (fineHit a s i) w := by
  rw [rowCount, card_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : number (w k) < numerator a s
  · rw [ite_eq_left h, ite_eq_left (show fineHit a s i k (w k) from h)]
  rw [ite_eq_right h, ite_eq_right (show ¬fineHit a s i k (w k) from h)]

variable {X : Type} {N a s : X → ℕ} {F : X → ℕ → ℕ}
  {H : (x : X) → Cuts.State (a x) → Row (Cuts.State (a x)) (3*a x)}
  {i : (x : X) → Cuts.State (a x)}

/-- A nonempty row has at least one mixed value below the threshold. -/
theorem empty_program
    (ha : Small N F (fun x => 2^a x)) (hs : Small N F s)
    (val : Program (fun z : Steps (fun x => 2^a x) => N z.1)
      (Program.indexed F (fun x => 2^a x))
      (fun z => number (H z.1 (i z.1) z.2))) :
    Program N F (fun x =>
      if i x ∈ empties (fun u => rowCount (fineHit (a x) (s x) u) (H x u)) then 1 else 0) := by
  have cut := (numerator_small ha hs).p.ix (fun x => 2^a x)
  have test := val.chooseLT cut (.const 1) (.const 0)
  have count := Program.finSum ha (q := fun x k =>
    if number (H x (i x) k) < numerator (a x) (s x) then 1 else 0) test
  have hits := count.agree fun x =>
    count_numeric (s := s x) (i x) (H x (i x))
  exact (hits.chooseEQ (.const 0) (.const 1) (.const 0)).agree fun x => by
    simp [empties]

end PolylogExtractors.Mosaic

end

/-! ## The set of empty rows computed from an input word -/

section

namespace PolylogExtractors.Mosaic
open Tower

/-- Rows where no mixed cell falls below the integer threshold. -/
@[expose] def runEmpties {j e f l n : ℕ}
    (ha : 80 ≤ deg j) (he : 6 * deg j ≤ e) (P : FoldLayout j e f l)
    (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f)
    (s : ℕ) (z : Word n) : Finset (Cuts.State (deg j)) :=
  emptySet P (kernelMixer ha he l (tripleBits j) mul c) s z

variable {X : Type} {N n j l s p : X → ℕ} {F : X → ℕ → ℕ}
  {e₀ : ℕ} {e : X → TagSizes e₀} {P : (x : X) → LayoutAt (j x) (e x) (l x)}
  {mul : Multiplication e₀} {c : Coefficient e₀}
  {z : (x : X) → Word (n x)} {i : (x : X) → Cuts.State (deg (j x))}

theorem TagRuns.emptyRow (run : TagRuns mul c) (read : ReadsLayout N F P)
    (ha : ∀ x, 80 ≤ deg (j x)) (he : ∀ x, 6 * deg (j x) ≤ (e x).val)
    (hn : Small N F n) (hs : Small N F s) (pz : Program N F (fun x => number (z x)))
    (pi : Program N F (fun x => (i x).val)) :
    Program N F (fun x =>
      if i x ∈ runEmpties (ha x) (he x) (P x) (mul (e x)) (c (e x)) (s x) (z x)
      then 1 else 0) := by
  let R x := 2^deg (j x)
  have val := run.mixedCell (read.ix R) (fun u => ha u.1) (fun u => he u.1)
    (hn.ix R) (pz.ix R) (i := fun u => i u.1) (k := fun u => u.2)
    (pi.ix R) read.rows.index.p
  exact empty_program (i := i)
    (H := fun x => (kernelMixer (ha x) (he x) (l x) (tripleBits (j x))
      (mul (e x)) (c (e x))).eval ((P x).labels (z x))) read.rows hs val

theorem TagRuns.packed (run : TagRuns mul c) (read : ReadsLayout N F P)
    (ha : ∀ x, 80 ≤ deg (j x)) (he : ∀ x, 6 * deg (j x) ≤ (e x).val)
    (hn : Small N F n) (hs : Small N F s) (hp : Small N F p)
    (pz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number (packRows (p x)
      (runEmpties (ha x) (he x) (P x) (mul (e x)) (c (e x)) (s x) (z x)))) := by
  let R x := 2^deg (j x)
  have test := run.emptyRow (read.ix R) (fun u => ha u.1) (fun u => he u.1)
    (hn.ix R) (hs.ix R) (pz.ix R) (i := fun u => u.2) read.rows.index.p
  exact packRows_program (E := fun x =>
    runEmpties (ha x) (he x) (P x) (mul (e x)) (c (e x)) (s x) (z x))
    read.rows hp test

end PolylogExtractors.Mosaic

end

/-! ## The two constant multiples in the selector layout -/

section

namespace PolylogExtractors.Mosaic
open Tower

/-- Address width giving field degree `3^42 * a` for the data. -/
@[expose] def runWidth (a : ℕ) := 2 * 3^41 * a

theorem runWidth_ge (a : ℕ) : 6*a ≤ runWidth a :=
  Nat.mul_le_mul_right a (by decide : 6 ≤ 2 * 3^41)

theorem fieldWidth_eq (a : ℕ) : 3 * runWidth a / 2 = 3^42 * a := by
  have twice (k : ℕ) : 3 * (2 * k * a) / 2 = k * 3 * a := by
    rw [show 3 * (2 * k * a) = 2 * (k * 3 * a) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [runWidth, twice, pow_succ 3 41]

theorem run_admissible (j : ℕ) :
    Even (runWidth (deg j)) ∧ ∃ t : ℕ, 3 * runWidth (deg j) / 2 = 2 * 3^t := by
  refine ⟨?_,⟨42+j, ?_⟩⟩
  · unfold runWidth
    rw [mul_assoc]
    exact even_two_mul _
  rw [fieldWidth_eq, deg, q, pow_add, mul_left_comm]

/-- Admissible address width at level `j`, certified to meet the minimum `e₀`. -/
@[expose] def runSize {e₀ : ℕ} (j : ℕ) (h : e₀ ≤ runWidth (deg j)) : TagSizes e₀ :=
  ⟨runWidth (deg j),h,run_admissible j⟩

/-- Folded grid with the prescribed stride and blocks for `l` field pairs. -/
@[expose] def runLayout (j l : ℕ) :
    FoldLayout j (runWidth (deg j)) (3 * runWidth (deg j) / 2) l where
  stride := gridStride (deg j)
  addr := 2 * 3^41
  data := 2 * 3^42 * l
  addr_eq := rfl
  data_eq := by rw [fieldWidth_eq]; ring

end PolylogExtractors.Mosaic

end

/-! ## Program bounds for the rounded stride and the number of rows -/

section

namespace PolylogExtractors.Mosaic
open Tower

private theorem rational_stride (a d : ℕ) (hd : 1 ≤ d) :
    ⌊(1 - 1/(d:ℝ)) * (a:ℝ)⌋₊ = (d-1)*a/d := by
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
  congr 1
  have nz : (d:ℝ) ≠ 0 := by positivity
  field_simp

theorem gridStride_exact (a : ℕ) : gridStride a = (3^36*64 - 1)*a/(3^36*64) := by
  rw [gridStride, tagSlack, div_div, ← rational_stride a (3^36*64) (by decide)]
  norm_num

/-- Least tower level `j` with `C₀ * scale n ≤ 3^j`. -/
abbrev runLevel (C₀ n : ℕ) := level (C₀ * scale n)

theorem runLevel_ge (C₀ n : ℕ) : C₀ ≤ deg (runLevel C₀ n) := by
  apply le_trans _ (Tower.large _)
  have := Nat.le_mul_of_pos_right C₀ (show 0 < scale n by unfold scale; omega)
  omega

variable {X : Type} {N n a : X → ℕ} {F : X → ℕ → ℕ}

theorem stride_program (ha : Small N F a) :
    Small N F (fun x => gridStride (a x)) :=
  (((Small.const (3^36*64-1)).mul ha).div (.const (3^36*64))).agree fun x =>
    (gridStride_exact (a x)).symm

theorem run_rows (C₀ : ℕ) (hn : Small N F n) :
    Small N F (fun x => 2^deg (runLevel C₀ (n x))) := by
  have init : Bounded N (fun x => 2^scale (n x)) := by
    refine ((Bounded.const (2^20)).mul
      (((Bounded.const 2).mul hn.b).add (.const 1) |>.mul (.const 2))).of_le fun x => ?_
    rw [scale, pow_add]
    exact Nat.mul_le_mul_left _ (Small.ceiling (by decide) _)
  refine ⟨((Small.const C₀).mul hn.scale).qLevel.degree.shift,
    (init.pow ((C₀+1)*6)).of_le fun x => ?_⟩
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Tower.small _)
  rw [show scale (n x) * ((C₀ + 1)*6) = 6 * (C₀ * scale (n x) + scale (n x)) by ring]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by unfold scale; omega) _)

theorem run_budget (ha : Small N F (fun x => 2^a x)) :
    Bounded N (fun x => 2^runWidth (a x)) := by
  refine (ha.b.pow (2 * 3^41)).of_le fun x => ?_
  rw [← pow_mul, mul_comm (a x), runWidth]

end PolylogExtractors.Mosaic

end

/-! ## Final packing and the short input branch -/

section

namespace PolylogExtractors.Mosaic
open Tower

/-- Pack the first empty row indices, returning zero for insufficient input or rows. -/
@[expose] def selectAt {j e f l n s : ℕ} (C : ℕ)
    (ha : 80 ≤ deg j) (he : 6 * deg j ≤ e) (hs : deg j ∣ s)
    (P : FoldLayout j e f l) (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (z : Word n) : Word s :=
  if n < C*s*scale n^2 then 0 else
    Strip.relabel (Nat.div_mul_cancel hs)
      (packRows (s / deg j) (runEmpties ha he P mul c s z))

variable {X : Type} {N n j l s : X → ℕ} {F : X → ℕ → ℕ}
  {e₀ : ℕ} {e : X → TagSizes e₀} {P : (x : X) → LayoutAt (j x) (e x) (l x)}
  {mul : Multiplication e₀} {c : Coefficient e₀} {z : (x : X) → Word (n x)}

theorem TagRuns.select (run : TagRuns mul c) (read : ReadsLayout N F P) (C : ℕ)
    (ha : ∀ x, 80 ≤ deg (j x)) (he : ∀ x, 6 * deg (j x) ≤ (e x).val)
    (hd : ∀ x, deg (j x) ∣ s x)
    (hn : Small N F n) (hs : Small N F s) (pz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number (selectAt C (ha x) (he x) (hd x) (P x)
      (mul (e x)) (c (e x)) (z x))) := by
  have val := run.packed read ha he hn hs (hs.div read.rowDegree) pz
  have thresh := ((Small.const C).mul hs).mul (hn.scale.power 2)
  refine (hn.p.chooseLT thresh.p (.const 0) val).agree fun x => ?_
  rw [selectAt]
  split
  · simp [number]
  exact (Strip.relabel_value _ _).symm

theorem run_reads {C₀ : ℕ} (h : ∀ x, e₀ ≤ runWidth (deg (runLevel C₀ (n x))))
    (hn : Small N F n) (hl : Small N F l) :
    ReadsLayout (j := fun x => runLevel C₀ (n x))
      (e := fun x => runSize _ (h x)) (l := l) N F
      (fun x => runLayout (runLevel C₀ (n x)) (l x)) := by
  have hq := ((Small.const C₀).mul hn.scale).qLevel
  have rows := run_rows C₀ hn
  exact ⟨hq, rows, (Small.const (2 * 3^41)).mul hq.degree, run_budget rows, hl,
    stride_program hq.degree, .const _, (Small.const (2 * 3^42)).mul hl⟩

end PolylogExtractors.Mosaic

end

/-! ## Uniform selector on all admissible word lengths -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {C₀ e₀ : ℕ} {mul : Multiplication e₀} {c : Coefficient e₀}

theorem run_large (h₁ : e₀ ≤ C₀) (n : ℕ) : e₀ ≤ runWidth (deg (runLevel C₀ n)) :=
  (h₁.trans (runLevel_ge C₀ n)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans (runWidth_ge _))

/-- This includes lengths s exceeding n. Only the short input branch then applies
    when C is positive. -/
@[expose] def runSelector (mul : Multiplication e₀) (c : Coefficient e₀)
    (h₀ : 80 ≤ C₀) (h₁ : e₀ ≤ C₀) (C l : ℕ) (p : SelectorCases C₀) :
    Word p.val.n → Word p.val.s :=
  let j := runLevel C₀ p.val.n
  let e := runSize j (run_large h₁ p.val.n)
  selectAt C (h₀.trans (runLevel_ge C₀ p.val.n)) (runWidth_ge _) p.property.2.1
    (runLayout j l) (mul e) (c e)

/-- The exact register format and the n+s budget in JointProjectionSelector. -/
theorem TagRuns.selector (run : TagRuns mul c)
    (h₀ : 80 ≤ C₀) (h₁ : e₀ ≤ C₀) (C l : ℕ) :
    Program (fun z : (p : SelectorCases C₀) × Word p.val.n => z.1.val.n + z.1.val.s)
      (fun z => registers [z.1.val.n,z.1.val.s,number z.2])
      (fun z => number (runSelector mul c h₀ h₁ C l z.1 z.2)) := by
  let X := (p : SelectorCases C₀) × Word p.val.n
  let n (z : X) := z.1.val.n
  let s (z : X) := z.1.val.s
  let N (z : X) := n z + s z
  let F (z : X) := registers [n z,s z,number z.2]
  have bn : Bounded N n := (Bounded.self N).of_le fun _ => Nat.le_add_right _ _
  have bs : Bounded N s := (Bounded.self N).of_le fun _ => Nat.le_add_left _ _
  have hn : Small N F n := ⟨.load (.const 0) bn.fits, bn⟩
  have hs : Small N F s := ⟨.load (.const 1) bs.fits, bs⟩
  have pz : Program N F (fun z => number z.2) := .load (.const 2) (bn.word fun z => z.2)
  have read := run_reads (fun z => run_large h₁ (n z)) hn (.const l)
  have val := run.select (N := N) (F := F) (n := n) (s := s)
    (j := fun z => runLevel C₀ (n z)) (e := fun z => runSize _ (run_large h₁ (n z)))
    (l := fun _ => l) (P := fun z => runLayout (runLevel C₀ (n z)) l)
    (z := fun z => z.2) read C (fun z => h₀.trans (runLevel_ge C₀ (n z)))
    (fun z => runWidth_ge (deg (runLevel C₀ (n z)))) (fun z => z.1.property.2.1) hn hs pz
  exact val.agree fun _ => rfl

end PolylogExtractors.Mosaic

end

/-! ## One program for domination and simultaneous selector tests -/

section

namespace PolylogExtractors

open Mosaic Tower Mosaic.Joint

/-- Keep the tag family with the selector. Later estimates for individual
answers then apply to precisely the map that satisfies the joint bound. -/
theorem joint_construction (h : MaskTaggedProducts) :
    ∃ (e₀ C₀ C l : ℕ) (mul : Multiplication e₀) (c : Coefficient e₀)
      (high : 80 ≤ C₀) (width : e₀ ≤ C₀), 1 ≤ l ∧ 1 ≤ C ∧ ∃ L : ℝ, 0 < L ∧
    let σ := runSelector mul c high width C l
    (∀ p, SelectorDomination C (σ p) ∧ MultiSelectorRank L (σ p)) ∧
    Program (fun z : (p : SelectorCases C₀) × Word p.val.n => z.1.val.n + z.1.val.s)
      (fun z => registers [z.1.val.n,z.1.val.s,number z.2])
      (fun z => number (σ z.1 z.2)) := by
  obtain ⟨e₀,l,_,hl,mul,c,tests,prod,coeff⟩ := h
  let C₀ := 80 + e₀ + shapePrice l + 10*slackDen + batchScale
  have high : 80 ≤ C₀ := by unfold C₀; omega
  have width : e₀ ≤ C₀ := by unfold C₀; omega
  have hb : shapePrice l ≤ C₀ := by unfold C₀; omega
  have hc : 10*slackDen ≤ C₀ := by unfold C₀; omega
  have room : batchScale ≤ C₀ := by unfold C₀; omega
  obtain ⟨B,_,cost⟩ := pool_cost
  let C := selectEntropy (shapePrice l) C₀
  have hC : 1 ≤ C := by unfold C selectEntropy; omega
  let L := rankFactor B (shapePrice l) C₀
  have hL : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by unfold L rankFactor; omega)
  have run : TagRuns mul c := ⟨prod,coeff⟩
  refine ⟨e₀,C₀,C,l,mul,c,high,width,hl,hC,L,hL,?_,run.selector high width C l⟩
  intro p
  let j := runLevel C₀ p.val.n
  let e := runSize j (run_large width p.val.n)
  have hf : 3*deg j ≤ 3 * runWidth (deg j) / 2 := by
    have := runWidth_ge (deg j)
    omega
  obtain ⟨corr,mask⟩ := (tests e).2.2 l le_rfl
  exact joint_bounds cost hl hb hc room (high.trans (runLevel_ge C₀ p.val.n)) (runWidth_ge (deg j))
    p.property.2.1 (runLayout j l) (tripleBits j) rfl p.property.2.2 hf rfl rfl rfl corr mask

theorem joint_of_tags (h : MaskTaggedProducts) : JointProjectionSelector := by
  obtain ⟨_,C₀,C,l,mul,c,high,width,_,hC,L,hL,law,run⟩ := joint_construction h
  exact ⟨C₀,C,(by decide : 1 ≤ 80).trans high,hC,L,hL,runSelector mul c high width C l,law,run⟩

end PolylogExtractors

end

/-! ## The local quadratic product and its polar form -/

section

namespace PolylogExtractors.Amplify.Chord

local notation "𝔽" => ZMod 2

/-- Data of one site, with the two halves in the order used by the product. -/
abbrev E (K : Type) (l : ℕ) := (Fin l → K) × (Fin l → K)

/-- One data block at each site. -/
abbrev V (ι K : Type) (l : ℕ) := ι → E K l

variable {K : Type} [Field K] {l : ℕ}

/-- Dot product of the two halves of a site's data. -/
@[expose] def prod (x : E K l) : K := ∑ j, x.1 j * x.2 j

/-- Symmetric bilinear cross term in the expansion of `prod (x + y)`. -/
@[expose] def polar (x y : E K l) : K :=
  ∑ j, (x.1 j * y.2 j + x.2 j * y.1 j)

theorem prod_add (x y : E K l) : prod (x+y) = prod x + prod y + polar x y := by
  simp only [prod, polar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (x.1 j + y.1 j) * (x.2 j + y.2 j) = _
  ring

theorem polar_comm (x y : E K l) : polar x y = polar y x :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem polar_add (x y z : E K l) : polar (x+y) z = polar x z + polar y z := by
  simp only [polar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (x.1 j + y.1 j) * z.2 j + (x.2 j + y.2 j) * z.1 j = _
  ring

theorem polar_scale (x y : E K l) (m : K) : polar x (m • y) = m * polar x y := by
  rw [polar, polar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.1 j * (m * y.2 j) + x.2 j * (m * y.1 j) = _
  ring

theorem polar_zero (y : E K l) : polar 0 y = 0 := by simp [polar]

variable [Algebra 𝔽 K]

/-- Single-coordinate tests in the opposite half detect both input halves. -/
theorem polar_separates {τ : K →ₗ[𝔽] 𝔽} (hτ : τ ≠ 0) {y : E K l}
    (h : ∀ x, τ (polar x y) = 0) : y = 0 := by
  refine Prod.ext (funext fun j => separates hτ fun a => ?_)
    (funext fun j => separates hτ fun a => ?_)
  · simpa [polar, Pi.single_apply, ite_mul, mul_comm] using h (0, Pi.single j a)
  · simpa [polar, Pi.single_apply, ite_mul, mul_comm] using h (Pi.single j a, 0)

/-- A field of binary degree f gives 2lf bits in a block. -/
theorem finrank_E [Fintype K] {f : ℕ} (hK : Fintype.card K = 2^f) (l : ℕ) :
    Module.finrank 𝔽 (E K l) = 2*l*f := by
  rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card] at hK
  have rank := congrArg (Nat.log 2) hK
  simp only [Nat.log_pow (by decide : 1 < 2)] at rank
  change Module.finrank 𝔽 ((Fin l → K) × (Fin l → K)) = _
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp only [rank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end PolylogExtractors.Amplify.Chord

end
