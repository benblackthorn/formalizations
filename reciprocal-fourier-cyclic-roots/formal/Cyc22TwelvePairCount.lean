module

public import Cyc22TwelvePairFits
public import Cyc22TwelveFoldZero
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex

/-- No quotient by a physical rotation, reflection or pair swap. -/
@[expose] def present (a : Row × Col) : Masks := (rows a.1,cols a.2)

theorem present_inj : Function.Injective present := by
  intro a b he
  exact Prod.ext (rows_injective (congrArg Prod.fst he))
    (cols_injective (congrArg Prod.snd he))

theorem present_mem (q : C22ProjectiveRoot) (a : Row × Col) :
    present a ∈ branch q 7 1 := by
  obtain ⟨r,hr⟩ := build_rows a.1
  obtain ⟨c⟩ := build_cols a.2
  have hb := (read_col c (z:=a.2) rfl).2.2
  exact (Fold.physical_agreement q (present a)).mpr
    ⟨exact_fits c r hr hb,r,c,(centre_raw c r.unit).mpr ⟨_,hb⟩,hr⟩

theorem recover {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ branch q 7 1) :
    ∃ a, present a = p := by
  obtain ⟨_,r,c,hpatt,hr⟩ := (Fold.physical_agreement q p).mp hp
  obtain ⟨b,hb⟩ := (centre_raw c r.unit).mp hpatt
  obtain ⟨x,hx⟩ := row_inverse r hr
  obtain ⟨y,hy⟩ := col_inverse c hb
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem exactly (q : C22ProjectiveRoot) :
    branch q 7 1 = Finset.univ.image present := by
  ext p
  rw [mem_image_univ_iff_mem_range]
  constructor
  · exact recover
  · rintro ⟨a,rfl⟩
    exact present_mem q a

/-- Actual ordered (9,10) filter, majority seven and one doubled column residue. -/
theorem count (q : C22ProjectiveRoot) : (branch q 7 1).card = 108900 := by
  rw [exactly,Finset.card_image_of_injective _ present_inj,Finset.card_univ,
    Fintype.card_prod,row_size,col_size]

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
