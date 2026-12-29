module

public import Cyc22EraseSegreFilterLevel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Finite spanning set: retain only the powers of total degree at most n.
    Duplicate words are harmless here. This is not a basis assertion. -/
@[expose] def window (u : Index → R) (n : ℕ) : Finset R :=
  (Finset.univ.filter (fun l : Box n => weightSum (unpack l) ≤ n)).image
    (fun l => word u (unpack l))

variable {s x : R} {u : Index → R} {n : ℕ}

theorem to_window (hx : Level s u n x) : SpanP s (window u n) x := by
  induction hx with
  | mono P e he =>
    have small (z : Index) : e z ≤ n := by
      apply le_trans _ he
      unfold weightSum
      exact Finset.single_le_sum (f := e) (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ z)
    let k : Box n := fun z => ⟨e z,Nat.lt_succ_of_le (small z)⟩
    have mem : word u e ∈ window u n :=
      Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
    exact .scale P (.basic mem)
  | add _ _ ha hb => exact .add ha hb

theorem from_window (hx : SpanP s (window u n) x) : Level s u n x := by
  induction hx with
  | basic mem =>
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    have h : Level s u n (ev s 1 * word u (unpack k)) :=
      .mono 1 _ (Finset.mem_filter.mp hk).2
    rwa [map_one,one_mul] at h
  | zero => exact .nil _ _ _
  | add _ _ ha hb => exact .add ha hb
  | scale P _ ih => exact .scale P ih

/-- Map from the plane polynomial ring to the radial closure. -/
abbrev takeWord (d : Plane) (q : ℂ) : Words →ₐ[ℂ] Track d q :=
  (toClosure (d.family q).g).comp (d.intoRaw q)

theorem word_surjective (d : Plane) (q : ℂ) : Function.Surjective (takeWord d q) := by
  intro y
  obtain ⟨z,hz⟩ := covers (d.family q).g y
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (d.relations q) z
  change d.intoRaw q P = z at hP
  refine ⟨P,?_⟩
  change toClosure (d.family q).g (d.intoRaw q P) = y
  rw [hP,hz]

theorem moving_section (d : Plane) (q : ℂ) : reference (d.moving q).F d.coeff = 1 := by
  have prop : reference (d.family q).F d.coeff = 1 := sub_eq_zero.mp (d.zero q .normalize)
  have h := congrArg (toClosure (d.family q).g) prop
  rw [read_ref,map_one] at h
  exact h

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
