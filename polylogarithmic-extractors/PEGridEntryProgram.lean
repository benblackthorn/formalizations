module

public import PEMaskTagScan

public section
noncomputable section

/-! # Uniform lookup of a coefficient with repeated tags allowed -/

section

namespace PolylogExtractors.Tagged

open Amplify Tower

/-- The selected table in the same basis as the product program. -/
@[expose] def maskedCoeff (e : Size) := table (coordinates e) (Masked.sites (index e) e.val)

theorem masked_nonzero (e : Size) (i : Word (e.val/2)) (a : Word e.val) :
    maskedCoeff e i a ≠ 0 := by
  have ok := Masked.sites_clear ((by decide : 1000 ≤ 10^16).trans e.property.1) (shape e)
  exact ((coordinates e).map_ne_zero_iff).mpr (ok.1 (idx i) a)

theorem masked_coeff_program :
    Program (fun z : CoeffInput => 2^z.1.val)
      (fun z => registers [z.1.val,number z.2.1,number z.2.2])
      (fun z => number (maskedCoeff z.1 z.2.1 z.2.2)) := by
  have h := Tagged.params (fun z : CoeffInput => z.1) (fun z => number z.2.1)
    (fun z => number z.2.2)
  simp only [maskedCoeff, table, number_coordinates]
  unfold encoded
  refine WordTag.candidate_program (j := fun z : CoeffInput => index z.1)
    (e := fun z => z.1.val) (i := fun z => idx z.2.1) (s := fun z => z.2.2)
    h (Masked.selectedPair_program h) ?_ ?_
  · exact Small.reg 1 (fun _ => rfl) (h.sites.b.of_le fun z => (idx z.2.1).isLt.le)
  · exact Program.reg 2 (fun _ => rfl) (h.width.b.word (fun z => z.2.2))

end PolylogExtractors.Tagged

end

/-! ## Products with half the sites controlled, allowing repeated tags -/

section

namespace PolylogExtractors

open Classical Finset in
/-- With distinct tags every site is unique at every summed address, so the
constant mask is admissible. -/
theorem MaskTagCorrelation.distinct {e f l : ℕ} {mul : Word f → Word f → Word f}
    {c : Word (e/2) → Word e → Word f} (hc : MaskTagCorrelation l mul c) :
    TagCorrelation l mul c := by
  intro h g hg half room i G β p q u v hβ hp hq hu hv
  have all (a : Fin h → Word e) :
      (univ.filter fun j => TagSingle i a (G j)) = univ :=
    filter_true_of_mem fun _ _ _ eq _ => i.injective eq
  simpa only [mul_one] using
    hc h g hg half room i G β p q u v (fun _ _ => 1) hβ hp hq hu hv
      (fun _ _ => by simp) (fun _ _ _ => by rw [all, card_univ, Fintype.card_fin]; omega)

open Tagged Amplify

/-- For each admissible field width, one polynomial in the chosen basis serves the
distinct and repeated tag estimates for all sufficiently large data widths. -/
theorem maskTaggedProducts : MaskTaggedProducts := by
  refine ⟨10^16, minPairs, by decide, by unfold minPairs; omega, Tagged.mul, maskedCoeff,
    ?_, mul_program, masked_coeff_program⟩
  intro e
  refine ⟨binary (coordinates e), masked_nonzero e, ?_⟩
  intro l hl
  have sep := Masked.sites_clear ((by decide : 1000 ≤ 10^16).trans e.property.1) (shape e)
  have size := Tower.card (index e)
  have eq := shape e
  rw [← degree e] at sep size eq
  have : CharP (Tower.K (index e)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Tower.K (index e))).injective 2
  have masked : MaskTagCorrelation l (Tagged.mul e) (maskedCoeff e) :=
    mask_correlation (coordinates e) (Masked.sites (index e) e.val) size sep e.property.1 eq hl
  exact ⟨masked.distinct, masked⟩

end PolylogExtractors

end

/-! ## Simultaneous selection with the prescribed tagged products -/

section

namespace PolylogExtractors

theorem jointProjectionSelector : JointProjectionSelector :=
  joint_of_tags maskTaggedProducts

end PolylogExtractors

end

/-! ## The embedding into eight blocks and the full first block -/

section

namespace PolylogExtractors.Grid

private def blocks {w a : ℕ} (ha : 0 < a) (hi : w < 8 * a ^ 3) :
    Fin w ↪ Fin 8 × Cube a where
  toFun i := (⟨i.val / a ^ 3,
    (Nat.div_lt_iff_lt_mul (pow_pos ha 3)).mpr (i.isLt.trans hi)⟩, blockPoint a i.val)
  inj' := by
    intro i j h
    have hb : i.val / a ^ 3 = j.val / a ^ 3 := congrArg (fun u => u.1.val) h
    have hx : blockPoint a i.val = blockPoint a j.val := congrArg Prod.snd h
    apply Fin.ext
    calc
      i.val = _ := (position_blockPoint (a := a) i.val).symm
      _ = j.val := by rw [hb, hx, position_blockPoint]

/-- The embedding fills block zero. Each other label uses one grid operation
    between the two specified blocks, restricted to the indices that are present. -/
theorem block_geometry (w : ℕ) (hw : 1 ≤ w) :
    ∃ a : ℕ, ∃ _ha : 0 < a, ∃ e : Fin w ↪ Fin 8 × Cube a,
      (∀ x : Cube a, ∃ i : Fin w, e i = (0, x)) ∧
      ∀ b c : Fin 8, ∀ l : GridLabel, ∀ i j : Fin w,
        blockPattern w (some (b, c, l)) i j =
          if (e j).1 = b ∧ (e i).1 = c then
            gridEntry a l (gridCoord (e i).2) (gridCoord (e j).2)
          else false := by
  obtain ⟨ha, hlo, hhi⟩ := blockSide_bounds hw
  let _ : NeZero (blockSide w) := ⟨ha.ne'⟩
  let e := blocks ha hhi
  refine ⟨blockSide w, ha, e, ?_, ?_⟩
  · intro x
    refine ⟨⟨position x, (position_lt x).trans_le hlo⟩, Prod.ext ?_ (blockPoint_position x)⟩
    exact Fin.ext (Nat.div_eq_of_lt (position_lt x))
  · intro b c l i j
    have hb : (e j).1 = b ↔ j.val / blockSide w ^ 3 = b.val := Fin.ext_iff
    have hc : (e i).1 = c ↔ i.val / blockSide w ^ 3 = c.val := Fin.ext_iff
    have hx (k : Fin w) : gridCoord (e k).2 = blockCoord (blockSide w) k.val :=
      gridCoord_blockPoint k.val
    simp only [blockPattern, hb, hc, hx]

end PolylogExtractors.Grid

end

/-! ## Restriction to the surviving rows and columns preserves partial permutations -/

section

namespace PolylogExtractors.Grid

theorem blockPattern_partial (w : ℕ) (hw : 1 ≤ w) (l : BlockLabel) :
    Partial (blockPattern w l) := by
  rcases l with _ | ⟨b, c, l⟩
  · simp only [Partial, blockPattern_none, decide_eq_true_eq]
    exact ⟨fun _ _ _ hj hk => hj.symm.trans hk, fun _ _ _ hj hk => hj.trans hk.symm⟩
  obtain ⟨a, ha, e, _, he⟩ := block_geometry w hw
  let _ : NeZero a := ⟨ha.ne'⟩
  have entry (i j : Fin w) (h : blockPattern w (some (b, c, l)) i j = true) :
      (e j).1 = b ∧ (e i).1 = c ∧ gridEntry a l (gridCoord (e i).2) (gridCoord (e j).2) = true := by
    rw [he] at h
    split at h
    · next hbc => exact ⟨hbc.1, hbc.2, h⟩
    · contradiction
  obtain ⟨hr, hc⟩ := gridEntry_partial (a := a) l
  constructor
  · intro i j k hj hk
    obtain ⟨hbj, _, hj'⟩ := entry i j hj
    obtain ⟨hbk, _, hk'⟩ := entry i k hk
    exact e.injective (Prod.ext (hbj.trans hbk.symm) (hr _ _ _ hj' hk'))
  · intro i j k hj hk
    obtain ⟨_, hcj, hj'⟩ := entry j i hj
    obtain ⟨_, hck, hk'⟩ := entry k i hk
    exact e.injective (Prod.ext (hcj.trans hck.symm) (hc _ _ _ hj' hk'))

end PolylogExtractors.Grid

end

/-! ## A single arithmetic program for all entry queries -/

section

namespace PolylogExtractors.Grid

theorem blockPattern_program {X : Type} {n w : X → ℕ} {v : X → ℕ → ℕ}
    {i j : (x : X) → Fin (w x)} (hw : Small n v w)
    (hi : Program n v (fun x => (i x).val)) (hj : Program n v (fun x => (j x).val))
    (l : BlockLabel) :
    Program n v (fun x => (blockPattern (w x) l (i x) (j x)).toNat) := by
  rcases l with _ | ⟨b, c, l⟩
  · apply (hi.chooseEQ hj (.const 1) (.const 0)).agree
    intro x
    by_cases he : i x = j x <;> simp [blockPattern_none, Fin.val_inj, he]
  have ha := blockSide_program hw
  have p := gridEntry_program ha (TripleProgram.coords ha hi) (TripleProgram.coords ha hj) l
  apply ((hj.div (ha.power 3)).chooseEQ (.const b.val)
    ((hi.div (ha.power 3)).chooseEQ (.const c.val) p (.const 0)) (.const 0)).agree
  intro x
  by_cases hb : (j x).val / blockSide (w x) ^ 3 = b.val <;>
    by_cases hc : (i x).val / blockSide (w x) ^ 3 = c.val <;> simp [blockPattern, hb, hc]

/-- The label table is fixed. The four registers hold the dimension, label, row and column. -/
theorem block_program {d : ℕ} (f : Fin d → BlockLabel) :
    Program (fun x : Query d => x.1)
      (fun x => registers [x.1, x.2.1.val, x.2.2.1.val, x.2.2.2.val])
      (fun x => (blockPattern x.1 (f x.2.1) x.2.2.1 x.2.2.2).toNat) := by
  let n := fun x : Query d => x.1
  let v := fun x : Query d => registers [x.1, x.2.1.val, x.2.2.1.val, x.2.2.2.val]
  have hw : Small n v n := ⟨.load (.const 0) (Bounded.self n).fits, .self _⟩
  have hp : Program n v (fun x => x.2.1.val) :=
    .load (.const 1) ((Bounded.const (n := n) d).of_le
      (f := fun x => x.2.1.val) fun x => x.2.1.isLt.le).fits
  have hi : Program n v (fun x => x.2.2.1.val) :=
    .load (.const 2) (hw.b.of_le (f := fun x => x.2.2.1.val) fun x => x.2.2.1.isLt.le).fits
  have hj : Program n v (fun x => x.2.2.2.val) :=
    .load (.const 3) (hw.b.of_le (f := fun x => x.2.2.2.val) fun x => x.2.2.2.isLt.le).fits
  exact program_at_index (p := fun x : Query d => x.2.1) hp
    (fun l x => (blockPattern x.1 (f l) x.2.2.1 x.2.2.2).toNat)
    (fun l => blockPattern_program (i := fun x => x.2.2.1) (j := fun x => x.2.2.2)
      hw hi hj (f l))

end PolylogExtractors.Grid

end
