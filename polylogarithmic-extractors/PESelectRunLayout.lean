module

public import PEExactGridDominates
public import PEVaryRowCombine

public section
noncomputable section

/-! # Uniform coefficient for an active selector -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Compression Tower

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
  {n j e f l s b C₀ C : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}

/-- Multiplier bounding the logarithmic rank slope plus one in units of (scale n)². -/
@[expose] def rankFactor (C b C₀ : ℕ) := finalRate C b*scalePrice C₀^2+1

theorem factor_ok (eq : deg j = selectorWidth C₀ n) :
    (slope C b (deg j) : ℝ) + 1 ≤ (rankFactor C b C₀ : ℝ) * (scale n:ℝ)^2 := by
  have ge : 1 ≤ scale n := by unfold scale; omega
  have v := Nat.mul_le_mul_left (finalRate C b) (Nat.pow_le_pow_left (width_bounds eq).2 2)
  have h : slope C b (deg j)+1 ≤ rankFactor C b C₀*scale n^2 := by
    unfold slope rankFactor
    rw [add_mul,one_mul,mul_assoc (finalRate C b) (scalePrice C₀^2),← mul_pow,← sq]
    exact Nat.add_le_add v (one_le_pow₀ ge)
  exact_mod_cast h

theorem Regime.multi (r : Regime P M n s) (cost : PoolCost C)
    (width : batchScale*scale n ≤ deg j) (card : RateCard b (deg j) e f l)
    (eq : deg j = selectorWidth C₀ n) {v : ℕ} (eqv : v*deg j = s) :
    MultiSelectorRank (rankFactor C b C₀) (fun z : Word n =>
      Strip.relabel eqv (packed P M s v z)) := by
  have hv := (Nat.le_mul_of_pos_right v (show 0 < deg j by have := card.pos; omega)).trans_eq eqv
  refine Lift.simultaneous_of_profiles (K := slope C b (deg j)) ?_ (factor_ok eq)
  intro t ht hn X Y _ _ x y w
  have prof := r.packed_profile (I := Fin t) cost width card
    (fun u i => x i u) (fun v i => y i v) hv (fun i => Strip.relabel eqv.symm (w i))
    (by simpa only [Fintype.card_fin] using ht) (by simpa only [Fintype.card_fin] using hn)
  rw [Fintype.card_fin] at prof
  have h (z : Word (v*deg j)) (a : Word s) :
      Strip.relabel eqv z = a ↔ z = Strip.relabel eqv.symm a := by
    subst s
    rfl
  simp only [h]
  exact prof

end PolylogExtractors.Mosaic.Joint

end

/-! ## The same rank guarantee on the constant and active branches -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Compression Tower

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
  {n j e f l s b C₀ C : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}

theorem constant_test (z : Word s) {L : ℝ} (h : 1 ≤ L) :
    MultiSelectorRank L (fun _ : Word n => z) := by
  refine Lift.simultaneous_of_profiles (K := 0) ?_ ?_
  · intro t _ _ X Y _ _ _ _ w
    refine ⟨fun _ _ => ?_,?_⟩
    · rw [abs_of_nonneg (Compression.unit _).1]
      exact (Compression.unit _).2
    intro H _ p q _ _
    let c := (ind (∀ i, z = w i) : ℂ)
    refine ⟨Matrix.of (fun _ _ => c),?_,?_⟩
    · rw [zero_mul]
      exact Price.const c
    simp [c]
  have ge : (1:ℝ) ≤ scale n := by exact_mod_cast (show 1 ≤ scale n by unfold scale; omega)
  rw [Nat.cast_zero,zero_add]
  exact h.trans (le_mul_of_one_le_right (zero_le_one.trans h) (one_le_pow₀ ge))

theorem grid_rank (cost : PoolCost C) (h₀ : b ≤ C₀) (hc : 10*slackDen ≤ C₀)
    (room : batchScale ≤ C₀) (shape : GridShape P b) (eq : deg j = selectorWidth C₀ n)
    (low : deg j ≤ s) (good : M.Good (2*cutoff (deg j)))
    (mask : MaskTagCorrelation l M.mul M.coeff) {v : ℕ} (eqv : v*deg j = s) :
    MultiSelectorRank (rankFactor C b C₀) (fun z : Word n =>
      if n < selectEntropy b C₀*s*scale n^2 then (0 : Word s)
      else Strip.relabel eqv (packed P M s v z)) := by
  by_cases small : n < selectEntropy b C₀*s*scale n^2
  · simp only [small,ite_true]
    exact constant_test 0 (by exact_mod_cast (show 1 ≤ rankFactor C b C₀ by
      unfold rankFactor; omega))
  simp only [small,ite_false]
  have fit : s ≤ n := by have := price_scale b s eq; omega
  obtain ⟨index,hb⟩ := width_reserve eq hc (low.trans fit)
  have plan := shape.plan index (h₀.trans hb) low fit
  have wide : batchScale*scale n ≤ deg j := (Nat.mul_le_mul_right _ room).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (width_bounds eq).1)
  have a : 1 ≤ deg j := le_trans (by decide) index.width
  have cap := (bundle_price a).trans (Nat.mul_le_mul_right _ shape.panel)
  have r : Regime P M n s :=
    ⟨index,low,fit,good,mask,plan.address,plan.ca,plan.cd,plan.ra,plan.rd⟩
  exact r.multi cost wide ⟨a,cap,shape.bits⟩ eq eqv

end PolylogExtractors.Mosaic.Joint

end

/-! ## Concrete mixer with the geometric kernel of degree 2t−1 -/

section

namespace PolylogExtractors.Mosaic

local notation "𝔽" => ZMod 2
variable {a e f l d : ℕ} {K : Type} [Field K] [Algebra 𝔽 K]

/-- In binary order both lists start with the zero element. -/
@[expose] def elements (enc : K ≃ₗ[𝔽] Word d) {b : ℕ} (i : Fin b) : K :=
  enc.symm (Place.word d i.val)

theorem elements_injective (enc : K ≃ₗ[𝔽] Word d) {b : ℕ} (h : b ≤ 2^d) :
    Function.Injective (elements (b := b) enc) := by
  intro x y hxy
  have eq := congrArg number (enc.symm.injective hxy)
  rw [Place.number_word, Place.number_word, Nat.mod_eq_of_lt (x.isLt.trans_le h),
    Nat.mod_eq_of_lt (y.isLt.trans_le h)] at eq
  exact Fin.ext eq

/-- The two initial d-bit segments follow the same field convention. -/
@[expose] def initialField (enc : K ≃ₗ[𝔽] Word d) (f : ℕ) : Word f →ₗ[𝔽] K :=
  enc.symm.toLinearMap.comp (Six.cut f d 0)

theorem initialField_onto (enc : K ≃ₗ[𝔽] Word d) (h : d ≤ f) :
    Function.Surjective (initialField enc f) := by
  intro y
  obtain ⟨x,hx⟩ := Six.split_onto (Nat.add_sub_of_le h) (enc y,0)
  have hcut : Six.cut f d 0 x = enc y := congrArg Prod.fst hx
  exact ⟨x, (congrArg enc.symm hcut).trans (enc.symm_apply_apply _)⟩

/-- Mixer with distinct slot tags and geometric sums of length `2 * cutoff a`. -/
@[expose] def kernelMixer (ha : 80 ≤ a) (he : 6*a ≤ e) (l : ℕ)
    (enc : K ≃ₗ[𝔽] Word (3*a)) (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) :
    Mixer (Cuts.State a) (Cuts.State a) (BundleIndex a) K e f l (3*a) where
  mul := mul
  coeff := c
  tag := privateTags ha he
  A j b := entry (2 * cutoff a) (elements enc j) (elements enc b)
  enc := enc
  π := initialField enc f

theorem kernelMixer_good (ha : 80 ≤ a) (he : 6*a ≤ e) (hf : 3*a ≤ f)
    (hw : e ≤ 2*f*l) (enc : K ≃ₗ[𝔽] Word (3*a)) {mul : Word f → Word f → Word f}
    {c : Word (e/2) → Word e → Word f} (hc : TagCorrelation l mul c) :
    (kernelMixer ha he l enc mul c).Good (2 * cutoff a) := by
  have fit : 2^a ≤ 2^(3*a) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hc, initialField_onto enc hf, geometric_spreads _ _ _
    (elements_injective enc fit) (elements_injective enc ((cutoff_fits ha).2.trans fit)),
    ?_, ?_, ?_, hw⟩
  · simpa only [BundleIndex, Fintype.card_fin] using (cutoff_spec a).2.2
  · rw [Fintype.card_fin]
    unfold bundleCount cutoff
    omega
  · rw [gridCard]
    exact tag_room ha he

end PolylogExtractors.Mosaic

end

/-! ## The same packed grid gives domination and simultaneous rank -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Tower
local notation "𝔽" => ZMod 2

private theorem relabel_pack {a s t r : ℕ} {pack : Finset (Cuts.State a) → Word t}
    (h : PackProperty r pack) (e : t = s) :
    PackProperty r (fun E => Strip.relabel e (pack E)) := by
  subst s
  exact h

theorem joint_bounds {C₀ l C : ℕ} (cost : PoolCost C) (hl : 1 ≤ l) (hb : shapePrice l ≤ C₀)
    (hc : 10*slackDen ≤ C₀) (room : batchScale ≤ C₀)
    {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K] {n j e f s : ℕ}
    (ha : 80 ≤ deg j) (he : 6*deg j ≤ e) (hs : deg j ∣ s)
    (P : FoldLayout j e f l) (enc : K ≃ₗ[𝔽] Word (3*deg j))
    {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (eq : deg j = selectorWidth C₀ n) (low : deg j ≤ s) (hf : 3*deg j ≤ f)
    (stride : P.stride = gridStride (deg j)) (addr : P.addr = 2*3^41) (data : P.data = 2*3^42*l)
    (corr : TagCorrelation l mul c) (mask : MaskTagCorrelation l mul c) :
    let M := kernelMixer ha he l enc mul c
    let E := selectEntropy (shapePrice l) C₀
    let σ := fun z : Word n => if n < E*s*scale n^2 then (0 : Word s) else
      Strip.relabel (Nat.div_mul_cancel hs) (packed P M s (s/deg j) z)
    SelectorDomination E σ ∧ MultiSelectorRank (rankFactor C (shapePrice l) C₀) σ := by
  intro M E σ
  have shape := run_shape stride addr data hl
  have width : e ≤ 2*f*l := P.addr_eq.symm.trans_le
    ((Nat.mul_le_mul_right _ shape.data).trans_eq P.data_eq)
  have good : M.Good (2*cutoff (deg j)) := kernelMixer_good ha he hf width enc corr
  let g (E : Finset (Cuts.State (deg j))) := Strip.relabel (Nat.div_mul_cancel hs)
    (packRows (s/deg j) E)
  constructor
  · apply packing_dom (pack := g) hb hc shape eq low (Nat.div_mul_cancel hs) good
    · exact fun h => relabel_pack (pack := packRows (s/deg j)) (packRows_subset h) _
    intro live z
    exact ite_eq_right (not_lt.mpr live)
  exact grid_rank cost hb hc room shape eq low good mask (Nat.div_mul_cancel hs)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Running the two supplied tagged-product programs at computed inputs -/

section

namespace PolylogExtractors.Mosaic

variable {e₀ : ℕ}

/-- Field word length, three halves of the admissible address width. -/
abbrev FieldWidth (e : TagSizes e₀) := 3 * e.val / 2

/-- Binary word multiplication operations indexed by admissible address widths. -/
abbrev Multiplication (e₀ : ℕ) :=
  (e : TagSizes e₀) → Word (FieldWidth e) → Word (FieldWidth e) → Word (FieldWidth e)

/-- Field coefficient lookup by slot tag and address at each admissible width. -/
abbrev Coefficient (e₀ : ℕ) :=
  (e : TagSizes e₀) → Word (e.val/2) → Word e.val → Word (FieldWidth e)

/-- The two computational clauses of `MaskTaggedProducts`. -/
structure TagRuns (mul : Multiplication e₀) (c : Coefficient e₀) : Prop where
  product :
    Program (fun z : (e : TagSizes e₀) × Word (FieldWidth e) × Word (FieldWidth e) =>
      2^z.1.val) (fun z => registers [z.1.val, number z.2.1, number z.2.2])
      (fun z => number (mul z.1 z.2.1 z.2.2))
  coefficient :
    Program (fun z : (e : TagSizes e₀) × Word (e.val/2) × Word e.val =>
      2^z.1.val) (fun z => registers [z.1.val, number z.2.1, number z.2.2])
      (fun z => number (c z.1 z.2.1 z.2.2))

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ}
  {mul : Multiplication e₀} {c : Coefficient e₀}

private theorem call_three {b d : TagSizes e₀ → ℕ}
    {g : (e : TagSizes e₀) → Word (b e) → Word (d e) → Word (FieldWidth e)}
    (run : Program (fun z : (e : TagSizes e₀) × Word (b e) × Word (d e) => 2^z.1.val)
      (fun z => registers [z.1.val, number z.2.1, number z.2.2])
      (fun z => number (g z.1 z.2.1 z.2.2)))
    {e : X → TagSizes e₀} (pe : Program N F (fun x => (e x).val))
    (budget : Bounded N (fun x => 2^(e x).val))
    {u : (x : X) → Word (b (e x))} {v : (x : X) → Word (d (e x))}
    (pu : Program N F (fun x => number (u x))) (pv : Program N F (fun x => number (v x))) :
    Program N F (fun x => number (g (e x) (u x) (v x))) := by
  refine run.runComputed (fun x => ⟨e x, u x, v x⟩) budget 3 ?_ ?_
  · intro k
    match k with
    | 0 => exact pe
    | 1 => exact pu
    | 2 => exact pv
    | k+3 => exact .const 0
  · intro x k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl

theorem TagRuns.multiply (h : TagRuns mul c)
    {e : X → TagSizes e₀} (pe : Program N F (fun x => (e x).val))
    (budget : Bounded N (fun x => 2^(e x).val))
    {u v : (x : X) → Word (FieldWidth (e x))}
    (pu : Program N F (fun x => number (u x))) (pv : Program N F (fun x => number (v x))) :
    Program N F (fun x => number (mul (e x) (u x) (v x))) :=
  call_three (b := FieldWidth) (d := FieldWidth) (g := mul) h.product
    (e := e) pe budget pu pv

theorem TagRuns.lookup (h : TagRuns mul c)
    {e : X → TagSizes e₀} (pe : Program N F (fun x => (e x).val))
    (budget : Bounded N (fun x => 2^(e x).val))
    {t : (x : X) → Word ((e x).val/2)} {u : (x : X) → Word (e x).val}
    (pt : Program N F (fun x => number (t x))) (pu : Program N F (fun x => number (u x))) :
    Program N F (fun x => number (c (e x) (t x) (u x))) :=
  call_three (b := fun e => e.val/2) (d := fun e => e.val) (g := c) h.coefficient
    (e := e) pe budget pt pu

end PolylogExtractors.Mosaic

end

/-! ## Reading blocks and computing a single tagged product -/

section

namespace PolylogExtractors.Mosaic

variable {X : Type} {N n l f r : X → ℕ} {F : X → ℕ → ℕ}

theorem block_numeric (h : ∀ x, n x = r x * f x)
    (i : (x : X) → Fin (r x)) {y : (x : X) → Word (n x)}
    (hf : Small N F f) (hi : Small N F (fun x => (i x).val))
    (py : Program N F (fun x => number (y x))) :
    Program N F (fun x => number (blocks (h x) (y x) (i x))) := by
  simp only [blocks, Strip.block]
  exact (py.relabel h).extract hf (hf.mul hi)

theorem data_numeric (i : (x : X) → Fin (l x)) {y : (x : X) → Word (2*f x*l x)}
    (hf : Small N F f) (hi : Small N F (fun x => (i x).val))
    (py : Program N F (fun x => number (y x))) :
    Program N F (fun x => number (decodeData (f x) (l x) (y x) (i x)).1) ∧
    Program N F (fun x => number (decodeData (f x) (l x) (y x) (i x)).2) := by
  have pair := block_numeric (fun x => Nat.mul_comm (2*f x) (l x)) i
    ((Small.const 2).mul hf) hi py
  simp only [decodeData, Strip.block]
  exact ⟨pair.extract hf (hf.mul (.const 0)), pair.extract hf (hf.mul (.const 1))⟩

variable {e₀ : ℕ} {mul : Multiplication e₀} {c : Coefficient e₀}

theorem TagRuns.site (h : TagRuns mul c) {e : X → TagSizes e₀}
    (he : Small N F (fun x => (e x).val)) (budget : Bounded N (fun x => 2^(e x).val))
    (hl : Small N F l)
    {t : (x : X) → Word ((e x).val/2)} {u : (x : X) → Word (e x).val}
    {y : (x : X) → Word (2*FieldWidth (e x)*l x)}
    (pt : Program N F (fun x => number (t x))) (pu : Program N F (fun x => number (u x)))
    (py : Program N F (fun x => number (y x))) :
    Program N F (fun x => number (taggedProduct (mul (e x)) (c (e x)) (t x)
      (u x, decodeData (FieldWidth (e x)) (l x) (y x)))) := by
  have hf : Small N F (fun x => FieldWidth (e x)) :=
    ((Small.const 3).mul he).div (.const 2)
  have ht := h.lookup (e := e) he.p budget pt pu
  let pairs := fun x => decodeData (FieldWidth (e x)) (l x) (y x)
  have args := data_numeric (l := fun z : Steps l => l z.1) (fun z => z.2)
    (y := fun z => y z.1) (hf.ix l) hl.index (py.ix l)
  have product := h.multiply (e := fun z : Steps l => e z.1)
    (he.p.ix l) (budget.pull Sigma.fst) args.1 args.2
  have total := Program.sumWords hf hl
    (u := fun x i => mul (e x) (pairs x i).1 (pairs x i).2) product
  exact h.multiply (e := e) he.p budget ht total

end PolylogExtractors.Mosaic

end

/-! ## Uniform parameters for the two folded projections -/

section

namespace PolylogExtractors.Mosaic
open Tower

/-- Folded layout with field width fixed by the chosen address width. -/
abbrev LayoutAt {e₀ : ℕ} (j : ℕ) (e : TagSizes e₀) (l : ℕ) :=
  FoldLayout j e.val (FieldWidth e) l

/-- Numerical inputs needed to run either projection and both tag routines. -/
structure ReadsLayout {X : Type} {e₀ : ℕ} {j l : X → ℕ} {e : X → TagSizes e₀}
    (N : X → ℕ) (F : X → ℕ → ℕ) (P : (x : X) → LayoutAt (j x) (e x) (l x)) : Prop where
  qSize : Small N F (fun x => q (j x))
  rows : Small N F (fun x => 2^deg (j x))
  address : Small N F (fun x => (e x).val)
  budget : Bounded N (fun x => 2^(e x).val)
  pairs : Small N F l
  stride : Small N F (fun x => (P x).stride)
  addr : Small N F (fun x => (P x).addr)
  data : Small N F (fun x => (P x).data)

variable {X : Type} {N j l : X → ℕ} {F : X → ℕ → ℕ}
  {e₀ : ℕ} {e : X → TagSizes e₀} {P : (x : X) → LayoutAt (j x) (e x) (l x)}

namespace ReadsLayout

theorem ix (h : ReadsLayout N F P) (r : X → ℕ) :
    ReadsLayout (fun z : Steps r => N z.1) (Program.indexed F r)
      (j := fun z => j z.1) (e := fun z => e z.1) (l := fun z => l z.1)
      (fun z => P z.1) :=
  ⟨h.qSize.ix r, h.rows.ix r, h.address.ix r, h.budget.pull Sigma.fst,
    h.pairs.ix r, h.stride.ix r, h.addr.ix r, h.data.ix r⟩

theorem width (h : ReadsLayout N F P) : Small N F (fun x => FieldWidth (e x)) :=
  ((Small.const 3).mul h.address).div (.const 2)

theorem rowDegree (h : ReadsLayout N F P) : Small N F (fun x => deg (j x)) :=
  (Small.const 2).mul h.qSize

theorem terms (h : ReadsLayout N F P) :
    Small N F (fun x => 2 * cutoff (deg (j x))) :=
  (Small.const 2).mul (((Small.const 128).mul h.rowDegree).add (.const 1))

theorem bundles (h : ReadsLayout N F P) :
    Small N F (fun x => bundleCount (deg (j x))) :=
  ((Small.const 200).mul (((Small.const 128).mul h.rowDegree).add (.const 1))).mul
    (.const (3^36))

end ReadsLayout

theorem index_program {i : (x : X) → Cuts.State (j x)}
    (pi : Program N F (fun x => (i x).val)) :
    Program N F (fun x => number (indexWord (i x))) :=
  pi.agree fun x => (indexWord_number (i x)).symm

end PolylogExtractors.Mosaic

end
