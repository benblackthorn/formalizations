module

public import ConductorDescent.Interval.LiftBlocked
public import ConductorDescent.Interval.ThirdTables

/-!
# Passing the two lift obstructions back to the time group

The order-three quotient used for normalizing the rows
is taken through the order-nine quotient. The common
choice of direction descends to the former, and the
second row reversal to the latter.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Digits

variable {G : Type u} [Group G] [Fintype G] {H : Type v} [CommGroup H] [Fintype H]

omit [Fintype G] [Fintype H] in
private theorem direction (π : G →* H) (σ : H →* Nine.Three) (e : Bool) :
    view (σ.comp π) e = (view σ e).comp π := by
  cases e <;> ext <;> simp [view]

omit [Fintype G] [Fintype H] in
private theorem rotate (π : G →* H) (σ : H →* Nine.Three) (e : Bool) :
    view (σ.comp π) e = σ.comp (view π e) := by
  cases e <;> ext <;> simp [view]

theorem conclude (left : Blocked (count Prism.left)) (right : Blocked (count Prism.right))
    (n : Fintype.card G = 27) : ¬ Third.Occurs G Prism.equal := by
  rintro ⟨a,b,ε,h⟩
  obtain ⟨Q,_,_,π,onto,size⟩ := Nine.quotient n
  have nine : Fintype.card (Multiplicative Q) = 9 := by rw [Fintype.card_multiplicative,size]
  obtain ⟨σ,surj⟩ := Nine.further nine
  obtain ⟨x,y,e,t,g,which,l,r⟩ := Prism.forms h n (π := σ.comp π) (surj.comp onto)
  rw [direction] at l r
  rw [rotate] at r
  obtain ⟨C⟩ := Nine.chart nine (view_onto surj e)
  obtain ⟨u⟩ := refine C g n nine onto l r
  have blocked : Blocked (count t) := which.elim (fun q => q ▸ left) (fun q => q ▸ right)
  exact blocked.impossible (singles which) u.split u.valid

end ConductorDescent.Interval.Lift
