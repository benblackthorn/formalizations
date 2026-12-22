module

public import PESelectRunLayout

public section
noncomputable section

/-! # Computing a tagged column or bundle coordinate -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {X : Type} {N n j l : X → ℕ} {F : X → ℕ → ℕ}
  {e₀ : ℕ} {e : X → TagSizes e₀} {P : (x : X) → LayoutAt (j x) (e x) (l x)}
  {mul : Multiplication e₀} {c : Coefficient e₀}
  {z : (x : X) → Word (n x)} {i k : (x : X) → Cuts.State (deg (j x))}
  {b : (x : X) → BundleIndex (deg (j x))}

theorem TagRuns.foldCell (run : TagRuns mul c) (read : ReadsLayout N F P)
    (hn : Small N F n) (pz : Program N F (fun x => number (z x)))
    (pk : Program N F (fun x => (k x).val))
    (t : (x : X) → Word ((e x).val/2)) (pt : Program N F (fun x => number (t x))) :
    Program N F (fun x => number (taggedProduct (mul (e x)) (c (e x)) (t x)
      ((P x).cell (k x) (z x)))) := by
  have key := index_program (i := k) pk
  have u := (Folded.program (j := j) hn read.qSize read.addr read.stride key pz).relabel
    (fun x => (P x).addr_eq)
  have y := (Folded.program (j := j) hn read.qSize read.data read.stride key pz).relabel
    (fun x => (P x).data_eq)
  have value := run.site (e := e) read.address read.budget read.pairs (t := t) pt u y
  exact value.agree fun _ => rfl

theorem TagRuns.foldPanel (run : TagRuns mul c) (read : ReadsLayout N F P)
    (hn : Small N F n) (pz : Program N F (fun x => number (z x)))
    (pi : Program N F (fun x => (i x).val)) {r : X → ℕ} (hr : Small N F r)
    (b : (x : X) → Fin (r x)) (pb : Small N F (fun x => (b x).val))
    (t : (x : X) → Word ((e x).val/2)) (pt : Program N F (fun x => number (t x))) :
    Program N F (fun x => number (taggedProduct (mul (e x)) (c (e x)) (t x)
      ((P x).panel (r x) (i x) (z x) (b x)))) := by
  have key := index_program (i := i) pi
  have a := Folded.program (j := j) hn read.qSize (hr.mul read.addr) read.stride key pz
  have v := Folded.program (j := j) hn read.qSize (hr.mul read.data) read.stride key pz
  have u := block_numeric (fun x => (P x).widthA (r x)) b read.address pb a
  have y := block_numeric (fun x => (P x).widthD (r x)) b
    (((Small.const 2).mul read.width).mul read.pairs) pb v
  have value := run.site (e := e) read.address read.budget read.pairs (t := t) pt u y
  exact value.agree fun _ => rfl

end PolylogExtractors.Mosaic

end

/-! ## Numeric positions of the two kinds of private tags -/

section

namespace PolylogExtractors.Mosaic

private theorem encode_column {R : ℕ} (D : ℕ) (i k : Fin R) :
    (finProdFinEquiv (i, finSumFinEquiv (.inl k : Fin R ⊕ Fin D))).val =
      k.val + (R+D) * i.val := rfl

private theorem encode_bundle {R D : ℕ} (i : Fin R) (b : Fin D) :
    (finProdFinEquiv (i, finSumFinEquiv (.inr b : Fin R ⊕ Fin D))).val =
      (R + b.val) + (R+D) * i.val := rfl

theorem column_tag {a e : ℕ} (ha : 80 ≤ a) (he : 6*a ≤ e)
    (i k : Cuts.State a) :
    number (privateTags ha he ⟨i, .inl k⟩) =
      k.val + (2^a + bundleCount a) * i.val :=
  (privateTags_number ha he ⟨i, .inl k⟩).trans (encode_column (bundleCount a) i k)

theorem panel_tag {a e : ℕ} (ha : 80 ≤ a) (he : 6*a ≤ e)
    (i : Cuts.State a) (b : BundleIndex a) :
    number (privateTags ha he ⟨i, .inr b⟩) =
      (2^a + b.val) + (2^a + bundleCount a) * i.val :=
  (privateTags_number ha he ⟨i, .inr b⟩).trans (encode_bundle i b)

end PolylogExtractors.Mosaic

end

/-! ## The column and bundle contributions before mixing -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {X : Type} {N n j l : X → ℕ} {F : X → ℕ → ℕ}
  {e₀ : ℕ} {e : X → TagSizes e₀} {P : (x : X) → LayoutAt (j x) (e x) (l x)}
  {mul : Multiplication e₀} {c : Coefficient e₀}
  {z : (x : X) → Word (n x)} {i k : (x : X) → Cuts.State (deg (j x))}
  {b : (x : X) → BundleIndex (deg (j x))}

theorem TagRuns.cell (run : TagRuns mul c) (read : ReadsLayout N F P)
    (ha : ∀ x, 80 ≤ deg (j x)) (he : ∀ x, 6 * deg (j x) ≤ (e x).val)
    (hn : Small N F n) (pz : Program N F (fun x => number (z x)))
    (pi : Program N F (fun x => (i x).val)) (pk : Program N F (fun x => (k x).val)) :
    Program N F (fun x => number (taggedProduct (mul (e x)) (c (e x))
      (privateTags (ha x) (he x) ⟨i x, .inl (k x)⟩)
      ((P x).labels (z x) ⟨i x, .inl (k x)⟩))) := by
  have tag := pk.add ((read.rows.p.add read.bundles.p).mul pi)
  have val := run.foldCell read hn pz (k := k) pk
    (fun x => privateTags (ha x) (he x) ⟨i x, .inl (k x)⟩)
    (tag.agree fun x => (column_tag (ha x) (he x) (i x) (k x)).symm)
  exact val.agree fun _ => rfl

theorem TagRuns.panel (run : TagRuns mul c) (read : ReadsLayout N F P)
    (ha : ∀ x, 80 ≤ deg (j x)) (he : ∀ x, 6 * deg (j x) ≤ (e x).val)
    (hn : Small N F n) (pz : Program N F (fun x => number (z x)))
    (pi : Program N F (fun x => (i x).val)) (pb : Small N F (fun x => (b x).val)) :
    Program N F (fun x => number (taggedProduct (mul (e x)) (c (e x))
      (privateTags (ha x) (he x) ⟨i x, .inr (b x)⟩)
      ((P x).labels (z x) ⟨i x, .inr (b x)⟩))) := by
  have tag := (read.rows.p.add pb.p).add ((read.rows.p.add read.bundles.p).mul pi)
  have val := run.foldPanel read hn pz (i := i) pi read.bundles b pb
    (fun x => privateTags (ha x) (he x) ⟨i x, .inr (b x)⟩)
    (tag.agree fun x => (panel_tag (ha x) (he x) (i x) (b x)).symm)
  exact val.agree fun _ => rfl

end PolylogExtractors.Mosaic

end

/-! ## Programs for geometric masks and weighted sums of row words -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j m : X → ℕ}

/-- The loop index supplies the exponent of each term of the geometric sum. -/
theorem kernel_program {u v : (x : X) → K (j x)}
    (hj : Small N F (fun x => q (j x))) (hm : Small N F m)
    (hu : Program N F (fun x => encoded (u x)))
    (hv : Program N F (fun x => encoded (v x))) :
    Program N F (fun x => encoded (∑ i ∈ Finset.range (m x), (u x * v x) ^ i)) := by
  have base := Program.mulK hj hu hv
  have powers := Program.powK (hj.ix m) (base.ix m) hm.index
  have total := Program.sumK hj.degree hm (u := fun x i => (u x * v x) ^ i.val) powers
  exact total.agree fun x =>
    congrArg encoded (Fin.sum_univ_eq_sum_range (fun i => (u x * v x) ^ i) (m x))

/-- At each bundle index, reuse the common input and read the weight and the second factor. -/
theorem mix_program {b : X → ℕ} {u : (x : X) → K (j x)}
    {w v : (x : X) → Fin (b x) → K (j x)}
    (hj : Small N F (fun x => q (j x))) (hm : Small N F m) (hb : Small N F b)
    (hu : Program N F (fun x => encoded (u x)))
    (hw : Program (fun z : Steps b => N z.1) (Program.indexed F b)
      (fun z => encoded (w z.1 z.2)))
    (hv : Program (fun z : Steps b => N z.1) (Program.indexed F b)
      (fun z => encoded (v z.1 z.2))) :
    Program N F (fun x => encoded (∑ i : Fin (b x), w x i *
      (∑ k ∈ Finset.range (m x), (u x * v x i) ^ k))) := by
  apply Program.sumK hj.degree hb
  have mask := kernel_program (hj.ix b) (hm.ix b) (hu.ix b) hv
  exact Program.mulK (hj.ix b) hw mask

end PolylogExtractors.Mosaic

end

/-! ## Encoding the field of degree three times the row width -/

section

namespace PolylogExtractors.Mosaic
open Tower
local notation "𝔽" => ZMod 2

theorem triple_degree (j : ℕ) : deg (j+1) = 3 * deg j := by
  unfold deg q
  rw [pow_succ]
  omega

/-- Relabel coordinates without changing any of the stored bits. -/
@[expose] def wordCast {n m : ℕ} (h : n = m) : Word n ≃ₗ[𝔽] Word m where
  toFun := Strip.relabel h
  invFun := Strip.relabel h.symm
  left_inv := by subst m; intro x; rfl
  right_inv := by subst m; intro x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Binary coordinates at the next tower level, with triple the current degree. -/
@[expose] def tripleBits (j : ℕ) : K (j+1) ≃ₗ[𝔽] Word (3 * deg j) :=
  (bits (j+1)).trans (wordCast (triple_degree j))

theorem tripleBits_number {j : ℕ} (z : K (j+1)) :
    number (tripleBits j z) = encoded z :=
  Strip.relabel_value (triple_degree j) (bits _ z)

theorem elements_number {j b : ℕ} (i : Fin b) :
    encoded (elements (tripleBits j) i) = i.val % 2^(3 * deg j) := by
  rw [← tripleBits_number, elements, LinearEquiv.apply_symm_apply, Place.number_word]

theorem initial_number {j f : ℕ} (z : Word f) :
    encoded (initialField (tripleBits j) f z) = number (window (3 * deg j) 0 z) := by
  change encoded ((tripleBits j).symm (window (3 * deg j) 0 z)) = _
  rw [← tripleBits_number, LinearEquiv.apply_symm_apply]

variable {X : Type} {N b j f : X → ℕ} {F : X → ℕ → ℕ}

theorem triple_q (hq : Small N F (fun x => q (j x))) :
    Small N F (fun x => q (j x + 1)) :=
  (hq.mul (.const 3)).agree fun x => (pow_succ 3 (j x)).symm

theorem elements_program (hq : Small N F (fun x => q (j x)))
    (i : (x : X) → Fin (b x)) (hi : Program N F (fun x => (i x).val)) :
    Program N F (fun x => encoded (elements (tripleBits (j x)) (i x))) :=
  (hi.mod ((Small.const 3).mul hq.degree).shift).agree fun x =>
    (elements_number (j := j x) (i x)).symm

theorem initial_program (hq : Small N F (fun x => q (j x)))
    {z : (x : X) → Word (f x)} (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => encoded (initialField (tripleBits (j x)) (f x) (z x))) :=
  (hz.extract ((Small.const 3).mul hq.degree) (.const 0)).agree fun x =>
    (initial_number (j := j x) (z x)).symm

end PolylogExtractors.Mosaic

end

/-! ## Computing a mixed cell by summing geometric masks -/

section

namespace PolylogExtractors.Mosaic
open Tower

private theorem weighted_numeric {j b m : ℕ} (u : K (j+1)) (w v : Fin b → K (j+1)) :
    encoded (∑ i, w i * (∑ k ∈ Finset.range m, (u * v i)^k)) =
      encoded (∑ i, entry m u (v i) * w i) :=
  congrArg encoded (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem mixed_program {X : Type} {N j m r b f : X → ℕ} {F : X → ℕ → ℕ}
    (hq : Small N F (fun x => q (j x))) (hm : Small N F m) (hb : Small N F b)
    (k : (x : X) → Fin (r x)) (pk : Program N F (fun x => (k x).val))
    {cell : (x : X) → Word (f x)} {panel : (x : X) → Fin (b x) → Word (f x)}
    (pc : Program N F (fun x => number (cell x)))
    (pp : Program (fun z : Steps b => N z.1) (Program.indexed F b)
      (fun z => number (panel z.1 z.2))) :
    Program N F (fun x => number (tripleBits (j x)
      (initialField (tripleBits (j x)) (f x) (cell x) +
        ∑ i, entry (m x) (elements (tripleBits (j x)) (k x))
          (elements (tripleBits (j x)) i) *
          initialField (tripleBits (j x)) (f x) (panel x i)))) := by
  let u x := elements (tripleBits (j x)) (k x)
  let v x := elements (b := b x) (tripleBits (j x))
  let w x i := initialField (tripleBits (j x)) (f x) (panel x i)
  have mix := mix_program (j := fun x => j x+1) (u := u) (w := w) (v := v)
    (triple_q hq) hm hb (elements_program hq k pk)
    (initial_program (j := fun z : Steps b => j z.1) (hq.ix b) pp)
    (elements_program (j := fun z : Steps b => j z.1) (hq.ix b)
      (fun z => z.2) hb.index.p)
  have weighted := mix.agree fun x =>
    weighted_numeric (j := j x) (m := m x) (u x) (w x) (v x)
  have result := Program.addK (triple_q hq).degree (initial_program hq pc) weighted
  exact result.agree fun _ => (tripleBits_number _).symm

end PolylogExtractors.Mosaic

end

/-! ## A geometric mixer with symbolic row and bundle counts -/

section

namespace PolylogExtractors.Mosaic
open Tower

/-- Mixer weighting panel entries by geometric sums of `m` terms over the next field. -/
@[expose] def geomMixer {r b e f l : ℕ} (j m : ℕ)
    (tags : Slot (Fin r) (Fin r) (Fin b) ↪ Word (e/2))
    (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f) :
    Mixer (Fin r) (Fin r) (Fin b) (K (j+1)) e f l (3 * deg j) where
  mul := mul
  coeff := c
  tag := tags
  A k t := entry m (elements (tripleBits j) k) (elements (tripleBits j) t)
  enc := tripleBits j
  π := initialField (tripleBits j) f

variable {X : Type} {N j m r b e f l : X → ℕ} {F : X → ℕ → ℕ}

theorem geom_program
    (hq : Small N F (fun x => q (j x))) (hm : Small N F m) (hb : Small N F b)
    (i k : (x : X) → Fin (r x)) (pk : Program N F (fun x => (k x).val))
    (tags : (x : X) → Slot (Fin (r x)) (Fin (r x)) (Fin (b x)) ↪ Word (e x/2))
    (mul : (x : X) → Word (f x) → Word (f x) → Word (f x))
    (c : (x : X) → Word (e x/2) → Word (e x) → Word (f x))
    (z : (x : X) → Slot (Fin (r x)) (Fin (r x)) (Fin (b x)) → Site (e x) (f x) (l x))
    (pc : Program N F (fun x => number (taggedProduct (mul x) (c x)
      (tags x ⟨i x,.inl (k x)⟩) (z x ⟨i x,.inl (k x)⟩))))
    (pp : Program (fun u : Steps b => N u.1) (Program.indexed F b)
      (fun u => number (taggedProduct (mul u.1) (c u.1)
        (tags u.1 ⟨i u.1,.inr u.2⟩) (z u.1 ⟨i u.1,.inr u.2⟩)))) :
    Program N F (fun x => number ((geomMixer (j x) (m x) (tags x) (mul x) (c x)).eval
      (z x) (i x) (k x))) := by
  have val := mixed_program hq hm hb k pk
    (panel := fun x t => taggedProduct (mul x) (c x)
      (tags x ⟨i x,.inr t⟩) (z x ⟨i x,.inr t⟩))
    pc pp
  exact val.agree fun _ => rfl

end PolylogExtractors.Mosaic

end

/-! ## Evaluating the selector's geometric mixer on the two folded projections -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {X : Type} {N n j l : X → ℕ} {F : X → ℕ → ℕ}
  {e₀ : ℕ} {e : X → TagSizes e₀} {P : (x : X) → LayoutAt (j x) (e x) (l x)}
  {mul : Multiplication e₀} {c : Coefficient e₀}
  {z : (x : X) → Word (n x)} {i k : (x : X) → Cuts.State (deg (j x))}

theorem TagRuns.mixedCell (run : TagRuns mul c) (read : ReadsLayout N F P)
    (ha : ∀ x, 80 ≤ deg (j x)) (he : ∀ x, 6 * deg (j x) ≤ (e x).val)
    (hn : Small N F n) (pz : Program N F (fun x => number (z x)))
    (pi : Program N F (fun x => (i x).val)) (pk : Program N F (fun x => (k x).val)) :
    Program N F (fun x => number ((kernelMixer (ha x) (he x) (l x)
      (tripleBits (j x)) (mul (e x)) (c (e x))).eval ((P x).labels (z x)) (i x) (k x))) := by
  let B x := bundleCount (deg (j x))
  have cell := run.cell read ha he hn pz (i := i) (k := k) pi pk
  have panel := run.panel (read.ix B) (fun u => ha u.1) (fun u => he u.1)
    (hn.ix B) (pz.ix B) (i := fun u => i u.1) (b := fun u => u.2) (pi.ix B)
    read.bundles.index
  have val := geom_program (r := fun x => 2^deg (j x)) (b := B)
    (e := fun x => (e x).val) (f := fun x => FieldWidth (e x)) (l := l)
    read.qSize read.terms read.bundles i k pk
    (fun x => privateTags (ha x) (he x)) (fun x => mul (e x)) (fun x => c (e x))
    (fun x => (P x).labels (z x)) cell panel
  exact val.agree fun _ => rfl

end PolylogExtractors.Mosaic

end

/-! ## Finding the last admissible numerator by integer comparison, defaulting to zero -/

section

namespace PolylogExtractors.Mosaic

private theorem latest_le (R W s : ℕ) {j : ℕ} (hj : j ≤ W+1) :
    latest R W s j ≤ W := by
  unfold latest
  exact Finset.sup_le fun _ hz =>
    Nat.le_of_lt_succ ((Finset.mem_range.mp (Finset.mem_filter.mp hz).1).trans_le hj)

private theorem latest_succ (R W s j : ℕ) :
    latest R W s (j+1) = if 200*s*W^R ≤ R*(W-j)^R then j else latest R W s j := by
  unfold latest
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.sup_insert]
    apply sup_eq_left.mpr
    exact Finset.sup_le fun _ hz =>
      (Finset.mem_range.mp (Finset.mem_filter.mp hz).1).le
  · rfl

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {a s : X → ℕ}

/-- R = 2^a is polynomially bounded. The number of iterations is R³+1,
and the powers inside the comparison have polynomial bit length. -/
theorem numerator_small (hr : Small N F (fun x => 2^a x))
    (hs : Small N F s) : Small N F (fun x => numerator (a x) (s x)) := by
  let W (x : X) := 2^(3*a x)
  have hw : Small N F W := (hr.power 3).agree fun x => by unfold W; rw [mul_comm 3,pow_mul]
  refine ⟨?_,hw.b.of_le fun x => latest_le _ _ _ (j := W x + 1) le_rfl⟩
  let len (x : X) := W x + 1
  let st (x : X) := latest (2^a x) (W x) (s x)
  have hlen : Small N F len := hw.add (.const 1)
  have space : Program.Space N len st :=
    .poly hw.b fun x _ hj => latest_le _ _ _ hj
  change Program N F (fun x => st x (len x))
  refine .loop st hlen.p hlen.b ?_ space ?_
  · exact (Program.const 0).agree fun _ => by simp [st,latest]
  · have left := ((Program.const 200).mul hs.p).mul (hw.p.exp hr)
    have r := hr.up len st
    have z := (hlen.step st).p
    have right := r.p.mul (((hw.up len st).p.sub z).exp r)
    exact ((left.up len st).chooseLE right z (Program.state space)).agree fun _ =>
      (latest_succ _ _ _ _).symm

end PolylogExtractors.Mosaic

end
