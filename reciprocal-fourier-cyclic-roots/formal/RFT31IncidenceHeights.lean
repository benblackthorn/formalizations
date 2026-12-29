module

public import RFT31IncidenceFlags
public import RFT31IncidenceBinding
import Mathlib.Data.Fintype.EquivFin

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

theorem frame_exists (n : ℕ) [NeZero n] : Nonempty (Frame n) := by
  have hc : Fintype.card (ZMod n) = Fintype.card (Option (Fin (n - 1))) := by
    rw [ZMod.card, Fintype.card_option, Fintype.card_fin]
    have hn := NeZero.pos n
    omega
  let e := Fintype.equivOfCardEq hc
  exact ⟨⟨e.trans (Equiv.swap (e 0) none), by simp⟩⟩

theorem probe_slot (F : Frame n) (h : ZMod n) (b : Fin (n - 1) → ℤ) (i : Occ n d) :
    probe (slot F h d i) b = jump (fullHeight F b) h d i := by
  rw [slot, probe_arrow]
  cases i with
  | inl j => rfl
  | inr j => exact sub_self _

theorem row_separates (F : Frame n) (hx : torsion x) (hv : fixedOrder v C)
    (hr : relation x v d) (hs : noSlopes x) :
    separates (fun r : Constraint x v d => row F r) := by
  intro b hb
  have hz : fullHeight F b 0 = 0 := by rw [fullHeight, F.atZero]; rfl
  have ht : ∀ j, fullHeight F b j = 0 := by
    apply constraints_rigid hx (fixed_torsion hv) hr hs _ hz
    intro r
    have hu := hb r
    change probe (row F r) b = 0 at hu
    rw [row, probe_sub, probe_slot, probe_slot] at hu
    exact sub_eq_zero.mp hu
  intro j
  have hj := ht (F.entry.symm (some j))
  rw [fullHeight, Equiv.apply_symm_apply] at hj
  exact hj

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
