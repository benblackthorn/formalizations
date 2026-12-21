module

public import OAITensorPrice
public import WGeoBase

import OAITensorPriceBasic
import OAITensorPriceWidth

/-! # Supplying the rectangle through a rank factorization -/

public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

private theorem dist_horizontal (a b y : ℝ) :
    dist (xy a y) (xy b y) = |a-b| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

theorem width_rectangle (s : ℝ) (hs : 0 < s) (A : Type) :
    Width (rectangle s A).supp (1+s) := by
  let vertices : Fin 6 → Plane := ![top s, bot s, 0, bot (-s), top (-s), cent]
  have support : (rectangle s A).supp ⊆ Set.range vertices := by
    intro p hp
    by_contra hn
    have away (i : Fin 6) : p ≠ vertices i := fun e => hn ⟨i, e.symm⟩
    obtain ⟨a, b, hab⟩ := hp
    apply hab
    simp [rectangle, stage, lines, show p ≠ top s from away 0,
      show p ≠ bot s from away 1, show p ≠ 0 from away 2,
      show p ≠ bot (-s) from away 3, show p ≠ top (-s) from away 4,
      show p ≠ cent from away 5]
  have perimeter : semiPerim vertices = 1+s := by
    rw [semiPerim]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (dist (top s) (bot s) + (dist (bot s) 0 + (dist 0 (bot (-s)) +
      (dist (bot (-s)) (top (-s)) + dist (top (-s)) cent))) +
      dist cent (top s)) / 2 = 1+s
    rw [dist_top_bot, dist_comm (bot (-s)) (top (-s)), dist_top_bot, ← xy_zero]
    simp only [bot, top, cent, dist_horizontal]
    rw [abs_of_nonpos (by linarith : -s/2 - 0 ≤ 0),
      abs_of_nonpos (by linarith : 0 - -(-s)/2 ≤ 0),
      abs_of_nonneg (by linarith : -(-s)/2 - 0 ≥ 0),
      abs_of_nonneg (by linarith : 0 - -s/2 ≥ 0)]
    ring
  exact perimeter ▸ (width_polygon vertices).subset support

private theorem perim_copy (s d : ℝ) :
    perim3 (top s) (bot s) (xy ((-s+d)/2) (1/2)) =
      (1 + Real.sqrt (1+d^2))/2 := by
  unfold perim3
  rw [dist_top_bot]
  simp only [bot, top, dist_xy]
  rw [show (-s/2 - (-s+d)/2)^2 + (0-1/2)^2 = (1+d^2)/4 by ring,
      show ((-s+d)/2 - -s/2)^2 + (1/2-1)^2 = (1+d^2)/4 by ring,
      Real.sqrt_div (by positivity : 0 ≤ 1+d^2)]
  have sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sqrt_four]
  ring

private theorem rank_factor {A : Type} [Fintype A] (M : Matrix A A ℂ) :
    ∃ U : Matrix A (Fin M.rank) ℂ, ∃ V : Matrix (Fin M.rank) A ℂ, U * V = M := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ M.mulVecLin.range M.finrank_range_mulVecLin
  let column (j : A) : M.mulVecLin.range :=
    ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  refine ⟨Matrix.of (fun i k => (b k).val i), Matrix.of (fun k j => b.repr (column j) k), ?_⟩
  ext i j
  have h := congrArg (fun v : M.mulVecLin.range => v.val i) (b.sum_repr (column j))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, column, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.mul_apply, Matrix.of_apply] using h

private theorem tp_factored_phase {A K : Type} [Fintype A] [Fintype K]
    (U : Matrix A K ℂ) (V : Matrix K A ℂ) (s : ℝ) (l r : Plane) :
    TP (lines (top s) (bot s) (top (-s)) (bot (-s)) A) (phase (U * V))
      (perim3 (top s) (bot s) l * bits A + perim3 (top (-s)) (bot (-s)) r * bits A +
        dist l r * bits K) := by
  classical
  -- Add a copy label and a rank label at each factor site.
  let L := (lines (top s) (bot s) (top (-s)) (bot (-s)) A).prod (Layout.wire l r A)
  let N := L.prod (Layout.wire l r K)
  let leftIndex (z : (Gate A × Pair A) × (K × K)) : A × A × A :=
    (z.1.1.1.1, z.1.1.1.2, z.1.2.1)
  let rightIndex (z : (Gate A × Pair A) × (K × K)) : A × A × A :=
    (z.1.1.2.1, z.1.1.2.2, z.1.2.2)
  have leftLocal : N.Local (Layout.triple (top s) (bot s) l A) leftIndex :=
    fun _ _ _ h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.2.1⟩
  have rightLocal : N.Local (Layout.triple (top (-s)) (bot (-s)) r A) rightIndex :=
    fun _ _ _ h => ⟨h.1.1.2.1, h.1.1.2.2, h.1.2.2⟩
  have leftWeight : N.At l (fun z => U z.1.2.1 z.2.1) :=
    fun _ _ h => congrArg₂ U (h.1.2.1 rfl) (h.2.1 rfl)
  have rightWeight : N.At r (fun z => V z.2.2 z.1.2.2) :=
    fun _ _ h => congrArg₂ V (h.2.2 rfl) (h.1.2.2 rfl)
  have sharedLeft := (tp_triple (top s) (bot s) l A).pull leftLocal
  have sharedRight := (tp_triple (top (-s)) (bot (-s)) r A).pull rightLocal
  have weighted := ((sharedLeft.mul sharedRight).mul leftWeight.tp).mul rightWeight.tp
  -- Trace connects the rank labels. Then sum out the two copy labels locally.
  refine (weighted.contractWire.contract.congr ?_).mono ?_
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    by_cases hab : a = b
    · by_cases hcd : c = d
      · rw [Finset.sum_eq_single (a,c)]
        · simp [leftIndex, rightIndex, triple, phase, hab, hcd, Matrix.mul_apply]
        · intro p _ hp
          by_cases hap : a = p.1
          · have hcp : c ≠ p.2 := fun h => hp (Prod.ext hap.symm h.symm)
            simp [leftIndex, rightIndex, triple, hcp]
          · simp [leftIndex, rightIndex, triple, hap]
        · simp
      · simp [leftIndex, rightIndex, triple, phase, hcd]
    · simp [leftIndex, rightIndex, triple, phase, hab]
  · simp only [add_zero, le_refl]

theorem tp_rank {A : Type} [Fintype A] [Nonempty A] (M : Matrix A A ℂ)
    (s x ρ : ℝ) (hxs : x ≤ s)
    (hρ : 0 ≤ ρ) (hr : (M.rank : ℝ) ≤ (2:ℝ)^ρ) :
    TP (rectangle s A) (charged M)
      ((3 + Real.sqrt (1+x^2)) * bits A + (s-x)*ρ) := by
  let l := xy ((-s+x)/2) (1/2)
  let r := xy ((s-x)/2) (1/2)
  have hbits : bits (Fin M.rank) ≤ ρ := by
    rcases Nat.eq_zero_or_pos M.rank with h | h
    · simpa [bits_eq, h] using hρ
    · have rankNonempty : Nonempty (Fin M.rank) := ⟨⟨0, h⟩⟩
      exact (bits_le_iff (Fin M.rank) ρ).mpr (by simpa only [Fintype.card_fin] using hr)
  obtain ⟨U, V, hM⟩ := rank_factor M
  have hphase := tp_factored_phase U V s l r
  rw [hM] at hphase
  have hright : perim3 (top (-s)) (bot (-s)) r = (1 + Real.sqrt (1+x^2))/2 := by
    have er : r = xy ((-(-s)+(-x))/2) (1/2) := by dsimp [r]; rw [neg_neg, sub_eq_add_neg]
    rw [er, perim_copy, neg_sq]
  have hspan : dist l r = s-x := by
    change dist (xy ((-s+x)/2) (1/2)) (xy ((s-x)/2) (1/2)) = _
    rw [dist_horizontal, abs_of_nonpos (by linarith : (-s+x)/2 - (s-x)/2 ≤ 0)]
    ring
  have hcenter : dist cent (0 : Plane) = 1 := by
    rw [← xy_zero]
    norm_num [cent, dist_xy]
  refine (hphase.tmul (tp_wire cent 0 (Pair A))).mono ?_
  rw [show perim3 (top s) (bot s) l = _ from perim_copy s x, hright, hspan,
    hcenter, one_mul, bits_prod]
  calc
    _ = (3 + Real.sqrt (1+x^2)) * bits A + (s-x) * bits (Fin M.rank) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hbits (sub_nonneg.mpr hxs)) _

end WalshRank.Bridge
