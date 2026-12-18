module

public import ConductorDescent.Applications.CharacterBins
public import ConductorDescent.Applications.DigitBin

/-!
# Directed bins of the two five-term progressions

The label steps are 1 and 7 modulo 25. Taking 7 as the first
step makes its companion −1, reversing the other progression.
Only the first two differences are isolated on a single side.
-/

public section

namespace ConductorDescent.Progression

/-- The five labels in step s with the mark at the centre. -/
@[expose]
def axis (s : Fin 25) : Finset (Fin 25) := {-(2 * s), -s, 0, s, 2 * s}

/-- The support of the fifth powers on the physical row. -/
@[expose]
def OnAxis (A : CyclicTime 29 → ℂ) (ζ : ℂ) (s : Fin 25) : Prop :=
  rowLabels 5 A = (axis s).image (SharpData.phase ζ)

/-- Time sites in the slot or slots at a given digit. -/
@[expose]
noncomputable def maskAt (A : CyclicTime 29 → ℂ) (ζ : ℂ) (i : Fin 25) :
    Finset (ZMod 29) :=
  physicalBlock A 5 (SharpData.phase ζ i)

/-- The ordered products of a given difference. -/
@[expose]
def pairs (s d : Fin 25) : Finset (Fin 25 × Fin 25) :=
  (axis s ×ˢ axis s).filter fun p => p.1 - p.2 = d

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {s : Fin 25}

theorem separated (hs : s = 1 ∨ s = 7) :
    -s ∉ axis (7 * s) ∧ s ∉ axis (7 * s) ∧
      -(2 * s) ∉ axis (7 * s) ∧ 2 * s ∉ axis (7 * s) ∧
      s ≠ 0 ∧ 2 * s ≠ 0 ∧ 3 * s ≠ 0 ∧ -s ≠ s ∧ -(2 * s) ≠ 2 * s := by
  rcases hs with rfl | rfl <;> decide

theorem axis_pairs (hs : s = 1 ∨ s = 7) :
    pairs s s = {(-s, -(2 * s)), (0, -s), (s, 0), (2 * s, s)} ∧
    pairs (7 * s) s = ∅ ∧
    pairs s (2 * s) = {(0, -(2 * s)), (s, -s), (2 * s, 0)} ∧
    pairs (7 * s) (2 * s) = ∅ ∧
    pairs s (3 * s) = {(s, -(2 * s)), (2 * s, -s)} ∧
    pairs (7 * s) (3 * s) = {(2 * (7 * s), -(2 * (7 * s)))} := by
  rcases hs with rfl | rfl <;> decide

variable {K : Type*} [Field K] {ω : K}

/-- The evaluation of an individual digit. -/
@[expose]
noncomputable def coeff (A : CyclicTime 29 → ℂ) (ζ : ℂ) (ω : K) (i : Fin 25) : K :=
  transform ω (maskAt A ζ i)

theorem OnAxis.total (ha : OnAxis A ζ s) (hζ : IsPrimitiveRoot ζ 25)
    (hω : IsPrimitiveRoot ω 29) (hs : s = 1 ∨ s = 7) :
    let f := coeff A ζ ω
    f (-(2 * s)) + f (-s) + f 0 + f s + f (2 * s) = 0 := by
  have hh := sum_transform hω A 5
  rw [ha, Finset.sum_image (SharpData.phase_injective hζ).injOn] at hh
  change ∑ i ∈ axis s, coeff A ζ ω i = 0 at hh
  rcases hs with rfl | rfl <;>
    simp (disch := decide) only [axis, Finset.sum_insert, Finset.sum_singleton] at hh <;>
    simpa only [add_assoc] using hh

variable [CharP K 5]

theorem OnAxis.products (ha : OnAxis A ζ s) (hζ : IsPrimitiveRoot ζ 25)
    (d : Fin 25) (ω : K) :
    bin A 5 (SharpData.phase ζ d) ω =
      ∑ p ∈ pairs s d, coeff A ζ ω p.1 * bar K (coeff A ζ ω p.2) := by
  have h := SharpData.phase_injective hζ
  rw [bin, SharpData.digit_bin hζ ha, Finset.sum_image]
  · rfl
  exact (h.prodMap h).injOn

end ConductorDescent.Progression
