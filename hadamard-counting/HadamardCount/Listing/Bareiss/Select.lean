/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.SelectState
import HadamardCount.Listing.Bareiss.BareissWidth

/-!
# The choice of pivot rows

`selectOne_success` shows that each step of the condensation keeps the invariant `Ready`:
the table holds the bordered minors of the pivots chosen so far, a positive pivot is
appended and the table condensed by exact quotients, and a zero pivot is skipped; no pivot
is negative. `select_pivots` concludes that on the Gram matrix `A Aᵀ` of an integer matrix,
`select` returns at the word size `cellBits A` pivot rows that form a basis of the row span
of `A`.
-/

public section

noncomputable section
namespace HadamardCount.Listing.Bareiss
open Matrix Elimination
variable {m n : ℕ}

theorem input_success (G : ZMat m m) (b : ℕ) (i j : Fin m) (h : (G i j).natAbs≤2^b) :
    Returns (inputWord (b:=b) G i.val j.val) ⟨G i j,h⟩ := by
  unfold inputWord
  rw [dite_eq_left i.isLt,dite_eq_left j.isLt]
  exact Returns.instr _ _ _ (by simp [h])

private theorem getCell {A : ZMat m n} {k : ℕ} {s : Schur m (cellBits A)} (h : Ready A k s)
    (i j : Fin m) :
    ∃ x : Word (cellBits A), Returns (s.table.read i.val j.val) x ∧
      x.val=singleMinor (rowGram A) (pivotRow s.pivots) i j := by
  obtain ⟨x,hx,he⟩ := h.rep.2.2 i.val i.isLt j.val j.isLt
  exact ⟨x,hx,he.trans (idealAt ..)⟩

private theorem updated_grid {A : ZMat m n} {k : ℕ} {s : Schur m (cellBits A)}
    (h : Ready A k s) (hk : k<m) (p : Word (cellBits A))
    (ep : p.val=singleMinor (rowGram A) (pivotRow s.pivots) ⟨k,hk⟩ ⟨k,hk⟩) :
    ∃ T : Grid m (cellBits A), Returns
      (grid m m (fun i j => do
        let x ← s.table.read i j
        let a ← s.table.read i k
        let c ← s.table.read k j
        quotient p x a c s.prev)) T ∧
      Represents T m m (idealTable (rowGram A) (s.pivots.push ⟨k,hk⟩)) := by
  apply grid_preserves _ _ _ _ le_rfl (by omega)
  intro i hi j hj
  let E := pivotRow s.pivots
  let K : Fin m := ⟨k,hk⟩
  let I : Fin m := ⟨i,hi⟩
  let J : Fin m := ⟨j,hj⟩
  let G := rowGram A
  obtain ⟨x,hx,ex⟩ := getCell h I J
  obtain ⟨a,ha,ea⟩ := getCell h I K
  obtain ⟨c,hc,ec⟩ := getCell h K J
  let y := singleMinor G (append E K) I J
  have hsize : Fintype.card ((Fin s.pivots.size ⊕ Fin 1) ⊕ Fin 1) ≤ m+2 := by
    simp only [Fintype.card_sum,Fintype.card_fin]; have := h.short; omega
  have hw : y.natAbs≤2^(cellBits A) := input_minor_fits G _ _ hsize
  have he : p.val*x.val-a.val*c.val=s.prev.val*y := by
    rw [ep,ex,ea,ec,h.prev]
    exact step_identity G E K I J h.det_ne
  let w : Word (cellBits A) := ⟨y,hw⟩
  have hq : Returns (quotient p x a c s.prev) w :=
    ⟨12,fun g hg => quotient_of_identity _ _ _ _ _ _ (ne_of_gt h.positive) he hw g hg⟩
  refine ⟨w,?_,?_⟩
  · apply Returns.bind hx
    apply Returns.bind ha
    apply Returns.bind hc
    exact hq
  · change y=idealTable G (s.pivots.push K) I.val J.val
    rw [idealAt,pushed_cell]

theorem selectOne_success {A : ZMat m n} {k : ℕ} {s : Schur m (cellBits A)}
    (hk : k<m) (h : Ready A k s) :
    ∃ S, Returns (selectOne n k s) S ∧ Ready A (k+1) S := by
  let K : Fin m := ⟨k,hk⟩
  obtain ⟨p,hr,ep⟩ := getCell h K K
  by_cases hp : 0<p.val
  · obtain ⟨T,hT,eT⟩ := updated_grid h hk p ep
    have hm : s.pivots.size<m := lt_of_le_of_lt h.short hk
    have hn : s.pivots.size<n := by
      simpa using positive_pivot_fits_rank A (pivotRow s.pivots) K (ep ▸ hp)
    let out : Schur m (cellBits A) := ⟨T,p,s.pivots.push K⟩
    refine ⟨out,?_,h.take hk p ep hp T eT⟩
    unfold selectOne
    apply Returns.bind (Returns.check _ hk)
    apply Returns.bind hr
    apply Returns.bind (Returns.instr 4 _ .gt (by rw [Int.compare_eq_gt.mpr hp]))
    apply Returns.bind (Returns.check _ (show s.pivots.size<n ∧ s.pivots.size<m from ⟨hn,hm⟩))
    apply Returns.bind (Returns.instr _ _ (s.pivots.push K) rfl)
    apply Returns.bind hT
    exact Returns.pure _
  · have hn := principal_nonnegative A (append (pivotRow s.pivots) K)
    have hh : 0 ≤ p.val := ep ▸ hn
    have hz : p.val=0 := by omega
    refine ⟨s,?_,h.skip hk (ep ▸ hz)⟩
    unfold selectOne
    apply Returns.bind (Returns.check _ hk)
    apply Returns.bind hr
    apply Returns.bind (Returns.instr 4 _ .eq (by simp [hz]))
    exact Returns.pure _

theorem select_pivots (A : ZMat m n) :
    ∃ rows, Returns (select (b:=cellBits A) n (rowGram A)) rows ∧ PivotBasis A rows := by
  let G := rowGram A
  let b := gramBits G
  let xs : Array (Fin m) := #[]
  obtain ⟨T,hT,eT⟩ : ∃ T : Grid m (cellBits A),
      Returns (grid m m (inputWord G)) T ∧ Represents T m m (idealTable G xs) := by
    apply grid_preserves _ _ _ _ le_rfl (by omega)
    intro i hi j hj
    let I : Fin m := ⟨i,hi⟩
    let J : Fin m := ⟨j,hj⟩
    have hfit := input_entry_fits G I J
    have hh : b≤cellBits A := by dsimp [cellBits,coeffBits,b,G]; nlinarith
    have hw : (G I J).natAbs ≤ 2^(cellBits A) := hfit.trans (Nat.pow_le_pow_right (by decide) hh)
    refine ⟨⟨G I J,hw⟩,input_success G _ I J hw,?_⟩
    change G I J=idealTable G xs I.val J.val
    rw [idealAt]; exact (empty_cell G (pivotRow xs) I J).symm
  let S : Schur m (cellBits A) := ⟨T,Word.one _,xs⟩
  have h0 : Ready A 0 S := by
    refine ⟨le_rfl,?_,(show (0:ℤ)<1 by decide),eT,by omega⟩
    exact (empty_den G (pivotRow xs)).symm
  obtain ⟨Y,hY,eY⟩ := loop_preserves (selectOne n) (Ready A) S m h0
    (fun k hk s hs => selectOne_success hk hs)
  refine ⟨Y.pivots,?_,eY.basis⟩
  unfold select
  apply Returns.bind hT
  apply Returns.bind hY
  exact Returns.pure _

end HadamardCount.Listing.Bareiss
