module

public import RFT41C14SixLedger
public import RFT41C14SixReachFive
public import RFT41C14SixRank
public import RFT41C14SixZeroOne
public import RFT41C14SixZeroTwo
public import RFT41C14SixOneTwo

public section

/- Pointwise joins only; take the actual long bit of each labelled order-14 mask, with false in
a tie. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open scoped Classical

variable {q : ℂ} {U V : Side}

/-- The predicate equality is required even if the elaborators
select different classical or constructive decision procedures. -/
private theorem join_charge {A B : Prop} [Decidable A]
    (cut : actual q (U,V) = if A then 5 else 6) (eq : A ↔ B) :
    charged q U V B := by
  unfold charged
  rw [cut]
  by_cases e : A
  · rw [ite_eq_left e,ite_eq_left (eq.mp e)]
  · rw [ite_eq_right e,ite_eq_right (fun b => e (eq.mpr b))]

theorem reach_input (hq : IsPrimitiveRoot q 14) : FiveKey q := by
  apply FiveKey.of_signed
  intro X Y M N six ya yb sep m5 nonempty
  exact RF.T41.Fourteen.Rows.Six.signed_reach5 hq six sep ya yb m5 nonempty

theorem apart_input (hq : IsPrimitiveRoot q 14) : ApartRanks q := by
  constructor
  · intro U V p sep t
    exact RF.T41.Fourteen.Rows.Six.literal_rank00 (U:=U) (V:=V) hq (mark U) (mark V)
      p.1.sizes.1 p.1.sizes.2 sep p.2.sizes.1 p.2.sizes.2 t
  · intro U V p sep t
    exact join_charge (RF.T41.Fourteen.Rows.Six.literal_rank01 (U:=U) (V:=V) hq (mark U) (mark V)
      p.1.sizes.1 p.1.sizes.2 sep p.2.sizes.1 p.2.sizes.2 t) Iff.rfl
  · intro U V p sep t
    exact join_charge (RF.T41.Fourteen.Rows.Six.literal_rank02 (U:=U) (V:=V) hq (mark U) (mark V)
      p.1.sizes.1 p.1.sizes.2 sep p.2.sizes.1 p.2.sizes.2 t) Iff.rfl

theorem shared_input (hq : IsPrimitiveRoot q 14) : SharedRanks q := by
  constructor
  · intro U V p hit t
    exact join_charge (RF.T41.Fourteen.Rows.Six.literal_rank10 (U:=U) (V:=V) hq (mark U) (mark V)
      p.1.sizes.1 p.1.sizes.2 hit p.2.sizes.1 p.2.sizes.2 t) Iff.rfl
  · intro U V p hit t
    exact RF.T41.Fourteen.Rows.Six.literal_rank11 (U:=U) (V:=V) hq (mark U) (mark V)
      p.1.sizes.1 p.1.sizes.2 hit p.2.sizes.1 p.2.sizes.2 t
  · intro U V p hit t
    exact join_charge (RF.T41.Fourteen.Rows.Six.literal_rank12 (U:=U) (V:=V) hq (mark U) (mark V)
      p.1.sizes.1 p.1.sizes.2 hit p.2.sizes.1 p.2.sizes.2 t) Iff.rfl

/-- Signed rank on all labelled masks, not a length theorem. -/
theorem labelled_fourteen (hq : IsPrimitiveRoot q 14) :
    labelled q= -8464344 :=
  labelled_of_tests hq (reach_input hq) (apart_input hq) (shared_input hq)

end RF.T41.Fourteen.Rows.SixTally
