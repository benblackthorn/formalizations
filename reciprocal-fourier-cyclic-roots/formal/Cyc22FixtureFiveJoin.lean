module

public import Cyc22FixtureFiveRecover
public import Cyc22FixtureFibreSizes

public section

/- Same q on the ordered masks. Only the explicit pointwise
carrier and statistics comparison belongs to a consuming owner. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {q : K} {S P : Finset Mask}
    {m d : Stat}

theorem necessity (hq : IsPrimitiveRoot q 22) (reads : Reads m d)
    (shape : ∀ w, w ∈ S ↔ w.1.card=9 ∧ w.2.card=9) :
    Necessary q m d S := by
  apply (necessary_iff_five hq reads shape).mpr
  intro w hw fit h8 h5 drop
  obtain ⟨su,sv⟩ := (shape w).mp hw
  have a := (reads w.1 su).1.trans (labelMajority_eq w.1).symm
  have b := (reads w.2 sv).1.trans (labelMajority_eq w.2).symm
  have v := (reads w.2 sv).2.trans (labelDoubles_eq w.2).symm
  have budget := fit.1
  exact five_force hq su sv (a.symm.trans h8) (b.symm.trans h5) (by omega) drop

theorem profile_counts (hq : IsPrimitiveRoot q 22)
    (reads : Reads m d) (r : Readout q m d S P) :
    (directed m P).card=121000 ∧ (both m P).card=242000 := by
  exact (exact_profile_iff hq r reads).mpr (necessity hq reads r.shape)

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
