module

public import Cyc22EraseSegreGauge

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ} {d : Plane}
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- The λ used in the compact section, now evaluated inside the
    *original* Critical quotient. Not merely at boundary marks. -/
@[expose] def exposed (d : Plane) (q : ℂ) : Prop :=
  ∃ v : Critical q central, v * sectionValue d (timeX q) (timeD q) = 1

/-- Agreement of plane entries with central coordinate products after radial scaling. -/
@[expose] def compatible (d : Plane) (q : ℂ) (r : d.Special q →ₐ[ℂ] Critical q central) : Prop :=
  ∀ i j, r (d.F q i j) = r (d.common q) * (timeX q i * timeD q j)

theorem necessary {r : d.Special q →ₐ[ℂ] Critical q central}
    (hr : compatible d q r) : exposed d q := by
  refine ⟨r (d.common q),?_⟩
  calc
    _ = r (reference (d.F q) d.coeff) := by
      unfold sectionValue reference
      rw [Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [map_mul,r.commutes,hr z.1 z.2,mul_left_comm]
    _ = 1 := by rw [section_one,map_one]

theorem section_principal (hq : IsPrimitiveRoot q 22)
    (lit : exposed d q) {ρ : d.Special q →ₐ[ℂ] R} (loc : Principal ρ (d.common q)) :
    ∃ r : d.Special q →ₐ[ℂ] Critical q central,
      Principal r (d.common q) ∧ compatible d q r ∧
      ∃ (f : Critical q central →ₐ[ℂ] R) (u : R →ₐ[ℂ] Critical q central),
        (∀ x, f (r x) = ρ x) ∧ (∀ x, u (ρ x) = r x) ∧
        (∀ y, u (f y) = y) ∧ (∀ z, f (u z) = z) := by
  obtain ⟨v,hv⟩ := lit
  obtain ⟨r,hr,hF,hH⟩ := section_map (d := d) (central_rows q) v hv
  have unit : sectionValue d (timeX q) (timeD q) * r (d.common q) = 1 := by
    rw [hr,mul_comm,hv]
  obtain ⟨c,hc⟩ := loc.unit
  obtain ⟨f,hx,hd,ht,prod⟩ := chart_pull (q := q) (d := d) ρ c hc
  have scaled (i j : G) :
      (1 : R) * (f.comp r) (d.F q i j) = (f v * c) * ρ (d.F q i j) := by
    change 1 * f (r (d.F q i j)) = _
    rw [one_mul,hF,map_mul,map_mul,prod,mul_assoc]
  have weight : (1 : R) = f v * c :=
    on_reference (ρ := f.comp r) (σ := ρ) (d.section_one q) scaled
  have agree (x : d.Special q) : f (r x) = ρ x := by
    have same (i j : G) : (1 : R) * (f.comp r) (d.F q i j) =
        (1 : R) * ρ (d.F q i j) := (scaled i j).trans (by rw [← weight])
    have e := on_all (ρ := f.comp r) (σ := ρ) (d.generated hq) same x
    rw [one_mul,one_mul] at e
    exact e
  obtain ⟨u,read⟩ := open_lift loc r _ unit
  have uc : u c * v = 1 := by
    have e := congrArg u hc
    rwa [map_mul,read,hr,map_one] at e
  have recover (y : Critical q central) : u (f y) = y := by
    refine read_all (q := q) (f := u.comp f) (g := AlgHom.id ℂ _) ?_ ?_ ?_ y
    · intro i
      change u (f (timeX q i)) = timeX q i
      rw [hx,map_mul,read,hF,(central_rows q).anchor,mul_one,← mul_assoc,uc,one_mul]
    · intro i
      change u (f (timeD q i)) = timeD q i
      rw [hd,map_mul,read,hF,(central_rows q).gauge,one_mul,← mul_assoc,uc,one_mul]
    · intro j
      change u (f (freqT q j)) = freqT q j
      rw [ht,map_neg,map_mul,read,hH,(central_rows q).gauge,one_mul,← mul_assoc,uc,
        one_mul,neg_neg]
  have inverse (z : R) : f (u z) = z := by
    obtain ⟨x,n,h⟩ := loc.denominator z
    have e := congrArg (fun t => f (u t)) h
    change f (u (ρ x)) = f (u (ρ (d.common q) ^ n * z)) at e
    rw [read,agree,map_mul,map_pow,read,map_mul,map_pow,agree] at e
    exact loc.cancel n _ _ (e.symm.trans h)
  refine ⟨r,⟨⟨_,unit⟩,?_,?_⟩,?_,f,u,agree,read,recover,inverse⟩
  · intro y
    obtain ⟨x,n,h⟩ := loc.denominator (f y)
    have e := congrArg u h
    rw [read,map_mul,map_pow,read,recover] at e
    exact ⟨x,n,e⟩
  · intro x h
    apply loc.clear x
    rw [← agree,h,map_zero]
  · intro i j
    rw [hr,hF]

theorem interior_iff (d : Plane) (hq : IsPrimitiveRoot q 22) :
    (∃ r : d.Special q →ₐ[ℂ] Critical q central,
      Principal r (d.common q) ∧ compatible d q r) ↔ exposed d q := by
  constructor
  · rintro ⟨r,_,same⟩
    exact necessary same
  · intro lit
    rcases canonicalOpen (d.common q) with @⟨R,ringR,algR,ρ,loc⟩
    let : CommRing R := ringR
    let : Algebra ℂ R := algR
    obtain ⟨r,reg,same,_⟩ := section_principal (d := d) (ρ := ρ) hq lit loc
    exact ⟨r,reg,same⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
