module

public import Cyc22RestPlacing

/-! The ordered labels recover all five parameters. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem row_inj {b d : Bool} {y z m n : F} (hm : m ≠ 0) (hn : n ≠ 0)
    (hr : rowSet b y m = rowSet d z n) : b = d ∧ y = z ∧ m = n := by
  have h0 := congrArg (fun U => keys U 0) hr
  have h1 := congrArg (fun U => keys U 1) hr
  cases b <;> cases d <;> simp [rowSet, make_zero, make_one] at h0 h1
  · exact ⟨rfl, rigid_copy more_rigid hm hn h0⟩
  · have e := congrArg Finset.card h0
    rw [copy_card _ _ hm, copy_card _ _ hn, more_size, less_size] at e
    omega
  · have e := congrArg Finset.card h0
    rw [copy_card _ _ hm, copy_card _ _ hn, more_size, less_size] at e
    omega
  · exact ⟨rfl, rigid_copy more_rigid hm hn h1⟩

theorem col_inj {k z l n : F} (hl : l ≠ 0) (hn : n ≠ 0)
    (hc : colSet k l = colSet z n) : k = z ∧ l = n := by
  have e := congrArg (fun V => keys V 0) hc
  simp only [colSet, make_zero] at e
  exact rigid_copy plus_rigid hl hn e

theorem encode_inj : Function.Injective encode := by
  rintro ⟨b, y, m, k, l⟩ ⟨d, z, n, v, h⟩ he
  have hr := congrArg Prod.fst he
  have hc := congrArg Prod.snd he
  change rowSet b y (m : F) = rowSet d z (n : F) at hr
  change colSet k (l : F) = colSet v (h : F) at hc
  obtain ⟨rfl, rfl, hmn⟩ := row_inj (Units.ne_zero m) (Units.ne_zero n) hr
  obtain ⟨rfl, hlh⟩ := col_inj (Units.ne_zero l) (Units.ne_zero h) hc
  rw [show m = n from Units.ext hmn, show l = h from Units.ext hlh]

/-- Equivalence from units to nonzero field residues. -/
@[expose] noncomputable def asNonzero : Fˣ ≃ ↥(Finset.univ.erase (0 : F)) where
  toFun u := ⟨u, Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩⟩
  invFun x := Units.mk0 x.1 (Finset.mem_erase.mp x.2).1
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

theorem parameter_count : Fintype.card Parameters = 24200 := by
  have hu : Fintype.card Fˣ = 10 := by
    rw [Fintype.card_congr asNonzero, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, field_size]
  simp only [Parameters, Fintype.card_prod, Fintype.card_bool, field_size, hu]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
