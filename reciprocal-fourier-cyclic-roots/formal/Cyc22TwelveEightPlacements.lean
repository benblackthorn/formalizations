module

public import Cyc22TwelveEightTickets

/-! Reading the original even and odd bands recovers the minority key and majority orientation. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem read_pack {X Y Z W : Keys} (e : pack X Y = pack Z W) : X = Z ∧ Y = W := by
  have a : keys (pack X Y) 0 = keys (pack Z W) 0 := congrArg (fun U => keys U 0) e
  have b : keys (pack X Y) 1 = keys (pack Z W) 1 := congrArg (fun U => keys U 1) e
  rw [pack_even, pack_even] at a
  rw [pack_odd, pack_odd] at b
  exact ⟨a, b⟩

theorem lone {t u : F} (e : ({t} : Keys) = {u}) : t = u := by
  apply Finset.mem_singleton.mp
  rw [← e]
  exact Finset.mem_singleton_self _

theorem read_rows {t u : F} {b d : Bool} {X Y : Keys} (sz : X.card = 8)
    (e : Plane.placed b X {t} = Plane.placed d Y {u}) :
    b = d ∧ t = u ∧ X = Y := by
  have not_one : X ≠ {u} := by
    intro q
    rw [q, Finset.card_singleton] at sz
    exact (by decide : (1 : ℕ) ≠ 8) sz
  cases b <;> cases d
  · have p := read_pack (show pack {t} X = pack {u} Y from e)
    exact ⟨rfl, lone p.1, p.2⟩
  · have p := read_pack (show pack {t} X = pack Y {u} from e)
    exact (not_one p.2).elim
  · have p := read_pack (show pack X {t} = pack {u} Y from e)
    exact (not_one p.1).elim
  · have p := read_pack (show pack X {t} = pack Y {u} from e)
    exact ⟨rfl, lone p.2, p.1⟩

theorem read_mark {t : F} {δ γ : Bool} {C : Keys} (n : C.card = 3)
    (a : C ⊆ Plane.paint t (Plane.mark δ)) (b : C ⊆ Plane.paint t (Plane.mark γ)) :
    δ = γ := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < C.card by rw [n]; decide)
  exact Plane.mark_unique ((Plane.color.mp (a hx)).symm.trans (Plane.color.mp (b hx)))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
