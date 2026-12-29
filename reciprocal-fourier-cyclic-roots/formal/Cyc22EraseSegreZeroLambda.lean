module

public import Cyc22EraseSegreZeroPeel

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a : ℂ} {m : SegreFamily q R}

theorem obstruction (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) (g : m.g = 1)
    (mu : (finalPlane q a).μ = m.μ) (nu : (finalPlane q a).ν = m.ν)
    (dead : reference m.F (finalPlane q a).coeff = 0) :
    ∃ P : Param, ev (0:ℂ) P = 1 ∧ ev m.s P = 0 := by
  let f := free_power (m := m) hq rad k₀ ok g mu nu dead
  let N : Powers := fun z => Classical.choose (f z)
  have each (z : Index) :
      ∃ y, Level m.s (entries m) (N z+1) y ∧ entries m z ^ (N z+1) = m.s*y :=
    Classical.choose_spec (f z)
  let n := weightSum N + 1
  let K := window (entries m) n
  have anchor : entries m (0,0) = 1 + m.s * algebraMap ℂ R (m.μ 0) := by
    change m.F 0 0 = _
    rw [m.time,g,one_mul]
  have step (x : R) (hx : SpanP m.s K x) : ∃ B, SpanP m.s K B ∧ x = m.s * B := by
    obtain ⟨B,hB,eqn⟩ := all_s (m.μ 0) anchor (top_exact N each) (from_window hx)
    exact ⟨B,to_window hB,eqn⟩
  obtain ⟨P,p0,kill⟩ := peel_pure K step
  have one : Level m.s (entries m) n 1 := by
    have e := (Level.coefficient m.s (entries m) 1).weak (Nat.zero_le n)
    rwa [map_one] at e
  exact ⟨P,p0,by simpa only [mul_one] using kill 1 (to_window one)⟩

/-- Divisibility in the actual ring, not just on its geometric points. -/
theorem lambda_factor (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) (g : m.g = 1)
    (mu : (finalPlane q a).μ = m.μ) (nu : (finalPlane q a).ν = m.ν) :
    ∃ P : Param, ev (0:ℂ) P = 1 ∧
      ∃ B : R, ev m.s P = reference m.F (finalPlane q a).coeff * B := by
  let L := reference m.F (finalPlane q a).coeff
  let π := specialize L
  let r := m.push π
  have rg : r.g = 1 := by
    change π m.g = 1
    rw [g,map_one]
  have dead : reference r.F (finalPlane q a).coeff = 0 := by
    have h : π (reference m.F (finalPlane q a).coeff) = 0 := parameter_zero L
    rw [read_ref] at h
    exact h
  obtain ⟨P,p0,h⟩ := obstruction (m := r) hq rad k₀ ok rg mu nu dead
  have hz : π (ev m.s P) = 0 := by
    change π (Polynomial.aeval m.s P) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact h
  exact ⟨P,p0,multiple_of_zero L (ev m.s P) hz⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
