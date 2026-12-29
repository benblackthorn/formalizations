module

public import BHT4TenthCosets
public import Mathlib.Topology.Compactness.Compact

public section

/- One fixed rectangular display for the cyclic generator's tenth
   power. Both the subgroup and the projection retain their labels. -/
namespace BHT4Block.Physical

open Filter BHT4Block.Velocity
open BHP3CRT.Cubic.Quintic.Phases BHP3Rect.Spectrum
open BHP3Rect (Site)
open scoped Topology

/-- Diagonalization of the tenth power by four phases free of torsion relations. -/
structure Frame (a : Full) where
  /-- Matrix of spectral basis vectors. -/
  E : Matrix Site Pack ℂ
  /-- Inverse basis matrix taking physical arrays to spectral coordinates. -/
  L : Matrix Pack Site ℂ
  /-- Four phases determining the moving part of the tenth power. -/
  p : Four
  /-- No nontrivial character of the four phases takes a torsion value. -/
  free : PowerFree p
  /-- Synthesis after analysis fixes physical coordinates. -/
  front : E * L = 1
  /-- Analysis after synthesis fixes spectral coordinates. -/
  back : L * E = 1
  /-- The prescribed phase diagonal represents the actual tenth power. -/
  tie : slice E L (phase p) = (view a)^(10 : ℕ)

theorem view_gen_one (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    view (gen ζ hζ 1) =
      BHP3Rect.literal (BHP3Rect.Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1 := by
  apply Matrix.ext
  intro i j
  exact gen_val ζ hζ 1 i j

theorem frame_exists (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    Nonempty (Frame (gen ζ hζ 1)) := by
  obtain ⟨p,E,L,h,e,l,t⟩ := literal_chart ζ hζ
  refine ⟨⟨E,L,p,h,e,l,?_⟩⟩
  rw [view_gen_one]
  exact t

namespace Frame

variable {a : Full} (D : Frame a)

/-- Matrix in the same spectral basis with phases supplied by a new torus point. -/
@[expose] noncomputable def chart (q : Four) : Space := slice D.E D.L (phase q)

theorem chart_zero : D.chart 1 = 1 := chart_one D.front

theorem chart_prod (u v : Four) :
    D.chart (u*v) = D.chart u * D.chart v := chart_mul D.back u v

private theorem seed : D.chart D.p = view (a^(10 : ℕ)) := by
  have e (n : ℕ) : view (a^n) = (view a)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ,pow_succ]
      change view (a^k) * view a = _
      rw [ih]
  exact D.tie.trans (e 10).symm

theorem chart_powers (n : ℤ) :
    D.chart (D.p^n) = view ((a^(10 : ℕ))^n) := by
  let d := a^(10 : ℕ)
  have pos (k : ℕ) : D.chart (D.p^k) = view (d^k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,D.chart_zero]; rfl
    | succ j ih =>
      rw [pow_succ,pow_succ,D.chart_prod,ih,D.seed]; rfl
  cases n with
  | ofNat k =>
    change D.chart (D.p^(k : ℤ)) = view (d^(k : ℤ))
    rw [zpow_natCast,zpow_natCast]
    exact pos k
  | negSucc k =>
    change D.chart (D.p^(-((k+1 : ℕ) : ℤ))) = view (d^(-((k+1 : ℕ) : ℤ)))
    rw [zpow_neg,zpow_natCast,zpow_neg,zpow_natCast]
    have e : view (d^(k+1 : ℕ)) * view ((d^(k+1 : ℕ))⁻¹) = 1 :=
      congrArg view (mul_inv_cancel (d^(k+1 : ℕ)))
    calc
      _ = D.chart ((D.p^(k+1 : ℕ))⁻¹) *
          (view (d^(k+1 : ℕ)) * view ((d^(k+1 : ℕ))⁻¹)) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc,← pos,← D.chart_prod,inv_mul_cancel,D.chart_zero,one_mul]

theorem tenth_range : carrier (cyclic (a^(10 : ℕ))) = Set.range D.chart := by
  let H := cyclic (a^(10 : ℕ))
  have cl : IsClosed (carrier H) := closed_image (Subgroup.closure {a^(10 : ℕ)})
  have base : slice D.E D.L (phase D.p) ∈ carrier H := by
    change D.chart D.p ∈ carrier H
    rw [D.seed]
    exact ⟨_,cyclic_self _,rfl⟩
  apply Set.Subset.antisymm
  · exact cyclic_subset _ (isCompact_range (show Continuous D.chart from
      chart_continuous D.E D.L)).isClosed (fun n => ⟨D.p^n,D.chart_powers n⟩)
  · rintro _ ⟨q,rfl⟩
    exact entire D.free D.front D.back cl (mul_mem H) (inv_mem H) base q

theorem near_image :
    ∀ᶠ U in 𝓝 (1 : Space), U ∈ carrier (cyclic a) ↔ U ∈ Set.range D.chart := by
  rw [← D.tenth_range]
  exact tenth_near a

theorem all_in (q : Four) : D.chart q ∈ carrier (cyclic a) := by
  have closed : IsClosed (carrier (cyclic a)) := closed_image (Subgroup.closure {a})
  have base : slice D.E D.L (phase D.p) ∈ carrier (cyclic a) := by
    change D.chart D.p ∈ carrier (cyclic a)
    rw [D.seed]
    exact ⟨_,(cyclic a).pow_mem (cyclic_self a) 10,rfl⟩
  exact entire D.free D.front D.back closed (mul_mem _) (inv_mem _) base q

theorem tangent_in (u : Angles) : slice D.E D.L (frequency u) ∈ germs (cyclic a) := by
  apply velocity_mem
  apply path_velocity D.front
  intro t
  rw [travel]
  exact D.all_in _

end Frame
end BHT4Block.Physical
