module

public import RFT41C14SixMatch

public section

/- The holes below are witnesses for the *original* labelled layers. They are not assumed
supplied by an external atlas. No decision procedure, numerical rank, or population is invoked.
-/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {P X Y M N : Finset I} {h i j : I}

theorem same_packet (hq : IsPrimitiveRoot q 14) (sep : Disjoint X Y)
    (dim : (X ∪ Y).card = M.card + 1) (ij : i ≠ j)
    (hole : ∀ x, x ∈ X ∪ Y ↔ x ≠ h) (missing : ∀ t, t ∈ M ↔ t ≠ i ∧ t ≠ j) :
    Signed (-q) X Y M N ↔ ∀ n ∈ N, matched M Y h i j n := by
  have hp := seven_root hq
  have live : (X ∪ Y).Nonempty := by
    apply Finset.card_pos.mp
    rw [dim]
    exact Nat.succ_pos _
  have nz : ∃ x ∈ X ∪ Y, atom (-q) h i j x ≠ 0 := by
    obtain ⟨x,hx⟩ := live
    exact ⟨x,hx,atom_ne hp ij ((hole x).mp hx)⟩
  rw [many hq sep dim _ nz (atom_long hp hole missing)]
  constructor
  · intro g n hn
    exact (one_mark (Y := Y) hp ij hole missing live n).mp (g n hn)
  · intro g n hn
    exact (one_mark (Y := Y) hp ij hole missing live n).mpr (g n hn)

end RF.T41.Fourteen.Rows.Six
