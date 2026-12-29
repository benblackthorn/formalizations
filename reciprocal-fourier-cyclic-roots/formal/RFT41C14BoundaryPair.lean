module

public import RFT41C14SafeLetter
public import RFT41C14ChirpPhase

public section

open RF.T41.Fourteen.Newton renaming phase_symm → phaseExchange

/- At U=B and V=Aᶜ the two transforms have exact, not just
   included, zero sets. Swapping them is ordinary transpose. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable {q : ℂ}

/-- Complex coordinate vector on the fourteen positions. -/
abbrev Axis := @RF.T41.Fourteen.PhysicalLength.Signal
/-- Subset of positions in the length-fourteen support test. -/
abbrev Mask := Finset Key

/-- Fourier value of a vector on the fourteen positions. -/
@[expose] def read (q : ℂ) (x : Axis) (i : Key) : ℂ := ∑ j, phase q i j * x j

/-- The given masks support the vectors and their complements support the opposite transforms. -/
structure Live (q : ℂ) (U V : Mask) (d x : Axis) : Prop where
  rows : ∀ i, d i ≠ 0 ↔ i ∈ U
  cols : ∀ j, x j ≠ 0 ↔ j ∈ V
  right : ∀ i, read q x i ≠ 0 ↔ i ∉ U
  left : ∀ j, read q d j ≠ 0 ↔ j ∉ V

variable {U V : Mask} {d x : Axis}

theorem Live.flip (h : Live q U V d x) : Live q V U x d :=
  ⟨h.cols,h.rows,h.left,h.right⟩

/-- Exclusion of live supports with a nonempty first mask of size at most seven. -/
@[expose] def SmallFree (q : ℂ) : Prop :=
  ∀ U V : Mask, U.Nonempty → U.card + V.card = 14 → U.card ≤ 7 →
    ∀ d x : Axis, ¬ Live q U V d x

theorem by_small (h : SmallFree q) : NoSupport q := by
  rintro A B sz hit proper ⟨x,d,hx,hfx,hd,hfd⟩
  have m : Live q B Aᶜ d x := by
    refine ⟨hd,fun i => (hx i).trans Finset.mem_compl.symm,hfx,?_⟩
    intro i
    have eq : read q d i = ∑ j : Key, q^(j.val*i.val) * d j := by
      unfold read
      exact Finset.sum_congr rfl fun j _ => by rw [phaseExchange q i j]; rfl
    rw [eq,hfd,Finset.mem_compl,not_not]
  have total : B.card + (Aᶜ).card = 14 := by
    have lt := Finset.card_le_univ A
    rw [ZMod.card] at lt
    rw [Finset.card_compl,ZMod.card]
    omega
  by_cases small : B.card ≤ 7
  · have non : B.Nonempty := Finset.card_pos.mp (sz ▸ Finset.card_pos.mpr hit)
    exact h B Aᶜ non total small d x m
  · exact h Aᶜ B (Support.other hit proper).1 ((Nat.add_comm _ _).trans total)
      (by omega) x d m.flip

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
