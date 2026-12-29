module

public import Cyc22EraseSegrePencilWindow

public section

/- Descent from the literal polynomial pencil to the saturated section.
   Neither an open immersion on points nor a reduced fibre suffices. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a : ℂ}

/-- The actual s-torsion descent, for the same shifted section. No
    choice of a special-fibre basis or finite degree is used here. -/
theorem track_regular_of_pencil (reg : RegularAt (embedRaw q param)) (a : ℂ) :
    RegularAt (sheetAt q a).s := by
  let g := (sheetAt q a).g
  let s := (sheetAt q a).s
  let f := denominator g s
  rcases canonicalOpen f with @⟨B,ringB,algB,r,loc⟩
  let : CommRing B := ringB
  let : Algebra ℂ B := algB
  obtain ⟨v,hv⟩ := loc.unit
  change v * r (denominator g s) = 1 at hv
  rw [denominator_map] at hv
  obtain ⟨⟨c,hc⟩,b,hb⟩ := inverses _ _ v hv
  have cancel : RegularAt g := ((finalPlane q a).family q).saturated_regular
  intro x hx
  have dead : r x = 0 := readable (q := q) (a := a) reg r c hc b hb hx
  obtain ⟨n,hn⟩ := loc.clear x dead
  change denominator g s ^ n * x = 0 at hn
  rw [ignore_charges (s := s) hx] at hn
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hn
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    exact ih (cancel _ hn)

theorem track_regular (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (a : ℂ) : RegularAt ((finalPlane q a).moving q).s :=
  track_regular_of_pencil (param_regular hq rad k₀) a

end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
