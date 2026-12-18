module

public import ConductorDescent.Applications.NativeWindow
public import ConductorDescent.Applications.NativeDomain
public import ConductorDescent.Applications.NativeFit

/-!
# Recovering the address from a successful column test

For each address try both signs of its quadratic pair. A success
provides the class sums needed by the moment identities, and hence
the actual address of the row.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

/-- A match for either sign of the quadratic moment pair. -/
@[expose]
def choices (b : Bank) (x y g : ℕ) : ℕ :=
  let u := expand g / 19
  let v := expand g % 19
  Plane.anyBit (fit b x y u v) 19 |||
  Plane.anyBit (fit b x y ((19-u)%19) ((19-v)%19)) 19

/-- A match in the specified range, together with the common tests. -/
@[expose]
def region (b : Bank) (x y start len : ℕ) : ℕ :=
  domain b &&& Plane.anyBit (fun k => choices b x y (start+k)) len

variable {b : Bank} {i x y g start len : ℕ}

private theorem opposite_residue {v : ℕ} (hv : v ≤ 19) :
    (↑((19-v)%19) : ZMod 19) = -(v : ZMod 19) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hv, ZMod.natCast_self, zero_sub]

private theorem match_zone (h : Valid b i) (hf : Flat (row b i)) (hc : centre (row b i) 0 = 0)
    (hx : x < 19) (hy : y < 19) (hg : g < 181) (ht : (choices b x y g).testBit i = true) :
    moment (row b i) 1 1 = ↑x ∧ moment (row b i) 1 2 = ↑y ∧ zone (row b i) = g := by
  rw [choices, Nat.testBit_or, Bool.or_eq_true, Plane.anyBit_iff, Plane.anyBit_iff] at ht
  rcases ht with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
  · obtain ⟨h₁, h₂, hu, hv⟩ := fit_moments h hf hc hx hy ha he
    exact ⟨h₁, h₂, by rw [zone, hu, hv, address_expand hg]⟩
  obtain ⟨h₁, h₂, hu, hv⟩ := fit_moments h hf hc hx hy ha he
  have hb : expand g / 19 ≤ 19 := by unfold expand; split <;> omega
  refine ⟨h₁, h₂, ?_⟩
  rw [zone, hu, hv, opposite_residue hb, opposite_residue (by omega),
    address_neg, address_expand hg]

theorem region_ok (hi : i < width) (hx : x < 19) (hy : y < 19) (hl : start+len ≤ 181)
    (ht : (region b x y start len).testBit i = true) :
    Valid b i ∧ Eligible x y (row b i) ∧ start ≤ zone (row b i) ∧ zone (row b i) < start+len := by
  rw [region, Nat.testBit_and, Bool.and_eq_true, Plane.anyBit_iff] at ht
  obtain ⟨hd, k, hk, he⟩ := ht
  obtain ⟨h, hf, hc, hr⟩ := in_domain hi hd
  obtain ⟨h₁, h₂, hz⟩ := match_zone h hf hc hx hy (g := start+k) (by omega) he
  exact ⟨h, ⟨hf, hc, hr, h₁, h₂⟩, by omega, by omega⟩

end ConductorDescent.Nineteen.Columns
