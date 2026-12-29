module

public import RFT31EdgeBalance
public import Mathlib.Data.Fintype.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {u : I → ℂ}
  {α : Type} {l : Filter α} {z : α → I → ℂ}

theorem dual_ne (hd : dual A B) (hu : u ≠ 0) : read A u ≠ 0 := by
  classical
  intro h
  apply hu
  funext j
  have hn : (Fintype.card I : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  have he := hd u (fun i => if i = j then 1 else 0)
  rw [h] at he
  simpa [mul_ite, hn] using he.symm

theorem zeros_proper {T : Type} [Fintype T] {f : T → ℂ} (hf : f ≠ 0) :
    zeros f ≠ Finset.univ := by
  intro h
  apply hf
  funext i
  exact (mem_zeros f i).mp (h.symm ▸ Finset.mem_univ i)

/-- A lost time coordinate would force an interior multiple on a
nonempty proper set of original frequency labels. -/
theorem limit_nonzero [l.NeBot] (hd : dual A B) (hw : avoids (Fintype.card I) w)
    (hu : u ≠ 0) (hz : Tendsto z l (𝓝 u)) (h : ∀ᶠ a in l, torus A B w (z a))
    (i : I) : u i ≠ 0 := by
  intro hi
  have he := balance hd hz h
  have hp : 0 < (zeros u).card := Finset.card_pos.mpr ⟨i, (mem_zeros u i).mpr hi⟩
  have hl : (zeros u).card < Fintype.card I :=
    lt_of_le_of_ne (zeros u).card_le_univ
      (fun e => zeros_proper hu ((zeros u).eq_univ_of_card e))
  have hs : (zeros (read A u)).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro h0
    rw [h0, Finset.sum_empty] at he
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (lt_trans hp hl).ne')
      (Nat.cast_ne_zero.mpr hp.ne') he.symm
  exact hw _ hs (zeros_proper (dual_ne hd hu)) _ hp hl he

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
