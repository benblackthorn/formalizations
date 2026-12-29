module

public import BHT4JointDimension
public import BHT4TowerLevel
public import BHT4TowerRates
public import BHC5OrdinaryTrace
public import BHT4OrderedProjection

public section

/- This adapter does not infer a Haar limit from a chart at one point.
   The two pre-dephasing laws are separate inputs for the actual C,G. -/
namespace BHT4Block.Physical

open scoped Matrix.Norms.Operator

/-- Representation of the phase unitary group by its underlying matrices. -/
@[expose] noncomputable def phaseRep : Full →* Space where
  toFun := view
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Real dimension of the span of infinitesimal subgroup directions. -/
@[expose] noncomputable def dimension (H : Subgroup Full) : ℕ :=
  Module.finrank ℝ (axes H)

end BHT4Block.Physical

namespace BHT4Block.Tower

open BHT4Block.Physical
open BHP3Rect.Level (attainable)
open Butson.SheetMeasure
open Filter Asymptotics
open scoped Topology

/-- Dimension of the fixed space of the ordinary tensor action as a real number. -/
@[expose] noncomputable def raw (H : Subgroup Full) (r : ℕ) : ℝ :=
  (Moments.ordinary (phaseRep.comp H.subtype) r : ℝ)

/-- Subtract the row and column phase count from the full fixed-space dimension. -/
@[expose] noncomputable def dephased (H : Subgroup Full) (r : ℕ) : ℝ :=
  raw H r - (2 * (Fintype.card (Word r) : ℝ) - 1)

theorem literal_size (r : ℕ) : (Fintype.card (Word r) : ℝ) = N r := by
  rw [order, Nat.cast_pow]
  norm_num [N]

theorem gauge_at_order (H : Subgroup Full) : dephased H = primed 1 (raw H) := by
  funext r
  unfold dephased primed Butson.SheetMeasure.gauge
  rw [literal_size, N, Nat.cast_one, mul_one]

/-- Positive limiting coefficient for the rescaled ordinary moment. -/
@[expose] def SignedMoment (H : Subgroup Full) : Prop :=
  ∃ A : ℝ, 0 < A ∧ Tendsto
    (fun r : ℕ => weight (dimension H) r * (raw H r / (100 : ℝ)^r)) atTop (𝓝 A)

theorem profiled {H : Subgroup Full} (h : SignedMoment H) :
    ∃ A : ℝ, 0 < A ∧ Profile 1 (dimension H) (dephased H) A := by
  obtain ⟨A,a,t⟩ := h
  have p : Profile 1 (dimension H) (raw H) A := by
    unfold Profile
    simpa only [peak_hundred] using t
  rw [gauge_at_order]
  exact ⟨A,a,p.dephase (by decide)⟩

/-- Group dimension bounds and resulting asymptotics of the two defect sequences. -/
structure Rates (c g : ℕ) (X Y : ℕ → ℝ) : Prop where
  /-- Four independent angular parameters give the cyclic dimension. -/
  cyclic : c = 4
  /-- The joint group has dimension at least six. -/
  joint : 6 ≤ g
  /-- Theorem 4 uses cyclic dimension one to six and a dimension difference of at least two. -/
  printed : 1 ≤ c ∧ c ≤ 6 ∧ 2 ≤ g - c
  /-- Both defects are positive at sufficiently large heights. -/
  positive : ∀ᶠ r in atTop, 0 < X r ∧ 0 < Y r
  /-- Each defect has a positive leading coefficient at its own dimension exponent. -/
  leading : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    IsEquivalent atTop X (mainTerm c A) ∧ IsEquivalent atTop Y (mainTerm g B) ∧
    Share c g X Y (B/A)
  /-- Rational share decays at least as fast as the reciprocal logarithm of the order. -/
  share : IsBigO atTop (fun r => Y r / X r) (fun r => 1 / Real.log (N r))
  /-- Gap is eventually bounded below by a positive multiple of the order squared over log cubed. -/
  gap : ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in atTop,
    K * (N r ^ 2 / Real.log (N r) ^ 3) ≤ X r - Y r

theorem fixed_space_rates (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (hc : SignedMoment (C ζ hζ)) (hg : SignedMoment (G ζ hζ)) :
    Rates (dimension (C ζ hζ)) (dimension (G ζ hζ))
      (dephased (C ζ hζ)) (dephased (G ζ hζ)) := by
  obtain ⟨A,a,x⟩ := profiled hc
  obtain ⟨B,b,y⟩ := profiled hg
  have dim : dimension (C ζ hζ) = 4 ∧ 6 ≤ dimension (G ζ hζ) :=
    physical_dimensions ζ hζ
  have x4 := x
  rw [dim.1] at x4
  refine ⟨dim.1,dim.2,?_,(x.eventual_pos a).and (y.eventual_pos b),
    ⟨A,B,a,b,equivalent x a,equivalent y b,x.share y (by decide) a⟩,
    share_rate dim.2 a b x4 y, gap_rate dim.2 a b x4 y⟩
  obtain ⟨dc,dg⟩ := dim
  omega

end BHT4Block.Tower
