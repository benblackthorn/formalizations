module

public import BHP8EighthPrint
public import BHP8MatchedRates

import BHP8EighthReadback

public section

/- Leading coefficients alone are not a readback. Match each actual
   first-row/column anchor by cancellation of the very same finite cut. -/
noncomputable section
namespace BHP8Eighth.Readback
open Filter
open scoped Real Topology
open Butson.EightMoment
open Butson.EightMoment.PeakBridge
open BHP8.Peak (cut Share)

theorem ordinary_from
    (strip : ∀ r, bareE r = cut 1 r + (bareA r).1 ∧ bareJ r = cut 1 r + (bareA r).2)
    (e : Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((bareE r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))))
    (j : Tendsto (fun r : ℕ => (r : ℝ)^3 * ((bareJ r : ℝ) / 36^r))
      atTop (𝓝 (27 / (4 * π))))
    (f : Share bareE bareJ)
    (a : Share (fun r => (bareA r).1) (fun r => (bareA r).2)) : ordinary := by
  have same (r : ℕ) :
      firstRank Complex.ofRealHom (bare r) (fun _ => 0) = (bareA r).1 ∧
      firstRank (Rat.castHom ℂ) (bare r) (fun _ => 0) = (bareA r).2 := by
    have x := bare_cut r
    have y := strip r
    rw [same_power] at x
    simp only [cut,one_mul] at y
    exact ⟨Nat.add_left_cancel (x.1.symm.trans y.1),Nat.add_left_cancel (x.2.symm.trans y.2)⟩
  simp only [ordinary,capacity,same_power,full_read,fun r => (same r).1,fun r => (same r).2]
  exact ⟨e,j,f,a⟩

/-- Leading term of the dephased share after one Fourier factor. -/
@[expose] def primedClock (q : ℕ) [NeZero q] : Prop :=
  Share (fun r => firstRank Complex.ofRealHom (attached q r) ((fun _ => 0),0))
    (fun r => firstRank (Rat.castHom ℂ) (attached q r) ((fun _ => 0),0))

theorem clock_from {q : ℕ} [NeZero q] (h : 8 ∣ q)
    (strip : ∀ r, clockE q r = cut q r + (clockA q r).1 ∧
      clockJ q r = cut q r + (clockA q r).2)
    (f : Share (clockE q) (clockJ q))
    (a : Share (fun r => (clockA q r).1) (fun r => (clockA q r).2)) :
    withClock q ∧ primedClock q := by
  have same (r : ℕ) :
      firstRank Complex.ofRealHom (clock q r) ((fun _ => 0),0) = (clockA q r).1 ∧
      firstRank (Rat.castHom ℂ) (clock q r) ((fun _ => 0),0) = (clockA q r).2 := by
    have x := attached_cut h r
    have y := strip r
    rw [same_clock] at x
    simp only [cut,Nat.mul_comm q (6^r)] at y
    exact ⟨Nat.add_left_cancel (x.1.symm.trans y.1),Nat.add_left_cancel (x.2.symm.trans y.2)⟩
  simp only [withClock,primedClock,same_clock,full_read,fun r => (same r).1,fun r => (same r).2]
  exact ⟨f,a⟩

open MeasureTheory
open Butson.EightMoment.Rotation

/- Only actual matched models may be supplied. The constructor has no
   hypothesis about ranks, limits, asymptotic equivalences or moments. -/
/-- Matched compact group models with Haar measures, dense generators and compatible exponents. -/
inductive Supplied {q : ℕ} [NeZero q] (h : 8 ∣ q) : Prop where
  | charts
    {K L M R W J R₂ W₂ J₂ : Mat Cell} (d : Input K L M R W J R₂ W₂ J₂)
    {C G : Type}
    [Group C] [TopologicalSpace C] [CompactSpace C] [ContinuousMul C]
    [MeasurableSpace C] [OpensMeasurableSpace C] [MeasurableMul C]
    [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μC : Measure C) [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
    (μG : Measure G) [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]
    {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (νC : Measure Circle) [IsProbabilityMeasure νC] [Measure.IsMulRightInvariant νC]
    {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (νG : Measure SO3) [IsProbabilityMeasure νG] [Measure.IsMulRightInvariant νG]
    (A : C →* Mat Cell) (c : CircleModel (dvd_trans (by decide : 4 ∣ 8) h) d A)
    (B' : G →* Mat Cell) (g : SpinModel (dvd_trans (by decide : 4 ∣ 8) h) d B')
    (e : ↥({1} : Set (ZMod q)ˣ) → C) (he : DenseRange (denseWord e))
    (j : ↥(Set.univ : Set (ZMod q)ˣ) → G) (hj : DenseRange (denseWord j))
    (te : ∀ u, (c.c.tick (e u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (tj : ∀ u, (g.c.tick (j u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (ca : ∀ i l, Continuous fun x => A x i l)
    (cb : ∀ i l, Continuous fun x => B' x i l)
    (ae : ∀ u, A (e u) = B (ZMod.unitsMap h u.val))
    (bj : ∀ u, B' (j u) = B (ZMod.unitsMap h u.val)) :
    Supplied h

theorem project {q : ℕ} [NeZero q] {h : 8 ∣ q} (p : Supplied h) :
    ordinary ∧ withClock q ∧ primedClock q := by
  cases p with
  | charts d μC μG νC νG A c B' g e he j hj te tj ca cb ae bj =>
    obtain ⟨xb,⟨re,rj,_,fb,ab⟩,xc,_,_,_,fc,ac⟩ :=
      matched_rates h d μC μG νC νG A c B' g e he j hj te tj ca cb ae bj
    exact ⟨ordinary_from xb re rj fb ab,clock_from h xc fc ac⟩

theorem printed (s : ∀ (q : ℕ) [NeZero q] (h : 8 ∣ q), Supplied h) :
    eighthRootTower := by
  refine ⟨(project (s 8 (dvd_refl 8))).1,?_⟩
  intro q inst h
  exact (project (s q h)).2.1

end BHP8Eighth.Readback
