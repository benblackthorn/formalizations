module

public import Cyc22BandEight54AddressOrder
public import Cyc22BandEight54Cover
import Mathlib.Algebra.BigOperators.Fin

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

/-- Row and column scale indices allowed by one address slot. -/
abbrev Lift (l : Fin 302) := Fin (nRows (address l).2.1) × Fin (nCols (address l).1)

/-- The long bit and both means are restored independently. The two
scale intervals depend on the joint address, not on arbitrary labels. -/
abbrev Ticket := Fin 2 × ZMod 11 × ZMod 11 × (Σ l : Fin 302, Lift l)

private theorem ladder_sum : (∑ l : Fin 302, ladder l) = 11300 := by
  rw [Fin.sum_univ_add (a := 184) (b := 118),
    Fin.sum_univ_add (a := 102) (b := 16)]
  have h₁ (i : Fin 184) : ladder (i.castAdd 118) = 25 := ite_eq_left i.isLt
  have h₂ (i : Fin 102) : ladder (Fin.natAdd 184 (i.castAdd 16)) = 50 := by
    change (if 184+i.val < 184 then 25 else if 184+i.val < 286 then 50 else 100) = 50
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  have h₃ (i : Fin 16) : ladder (Fin.natAdd 184 (Fin.natAdd 102 i)) = 100 := by
    change (if 184+(102+i.val) < 184 then 25 else
      if 184+(102+i.val) < 286 then 50 else 100) = 100
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [h₁,h₂,h₃,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

theorem ticket_count : Fintype.card Ticket = 2734600 := by
  have h : Fintype.card (Σ l : Fin 302, Lift l) = 11300 := by
    rw [Fintype.card_sigma]
    refine Eq.trans ?_ ladder_sum
    apply Finset.sum_congr rfl
    intro l _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact weight_read l
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,ZMod.card,h]

namespace Ticket

/-- Parity carrying the long row tuple in this ticket. -/
abbrev bit (w : Ticket) := w.1
/-- Origin for the row translation in the ticket. -/
abbrev z (w : Ticket) := w.2.1
/-- Origin for the column translation in the ticket. -/
abbrev center (w : Ticket) := w.2.2.1
/-- Address slot encoded by the ticket. -/
abbrev idx (w : Ticket) := w.2.2.2.1
/-- Column chart index read from the ticket address. -/
abbrev cid (w : Ticket) := (address w.idx).1
/-- Short row type read from the ticket address. -/
abbrev sid (w : Ticket) := (address w.idx).2.1
/-- Long row index read from the ticket address. -/
abbrev rid (w : Ticket) := (address w.idx).2.2
/-- Ticket row type with its chosen scale index. -/
abbrev rs (w : Ticket) : RowScale := ⟨w.sid,w.2.2.2.2.1⟩
/-- Ticket column type with its chosen scale index. -/
abbrev cs (w : Ticket) : ColScale := ⟨w.cid,w.2.2.2.2.2⟩
/-- Row dilation factor of the ticket. -/
abbrev d (w : Ticket) := factor w.rs.2
/-- Column dilation factor of the ticket. -/
abbrev e (w : Ticket) := factor w.cs.2

theorem dne (w : Ticket) : w.d ≠ 0 := small_ne w.rs
theorem ene (w : Ticket) : w.e ≠ 0 := slope_ne w.cs

theorem reconstruct {w v : Ticket} (bitEq : w.bit = v.bit) (hz : w.z = v.z)
    (hc : w.center = v.center) (hr : w.rs = v.rs) (hs : w.cs = v.cs)
    (hl : w.rid = v.rid) : w = v := by
  have i : w.idx = v.idx :=
    address_injective (Prod.ext (congrArg Sigma.fst hs) (Prod.ext (congrArg Sigma.fst hr) hl))
  rcases w with ⟨a,z,c,l,d,e⟩
  rcases v with ⟨b,y,k,m,t,f⟩
  change a = b at bitEq
  change z = y at hz
  change c = k at hc
  change l = m at i
  subst b
  subst y
  subst k
  subst m
  have h₁ : d = t := by
    apply Fin.ext
    exact congrArg (fun q : RowScale => q.2.val) hr
  have h₂ : e = f := by
    apply Fin.ext
    exact congrArg (fun q : ColScale => q.2.val) hs
  subst t
  subst f
  rfl

end Ticket

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
