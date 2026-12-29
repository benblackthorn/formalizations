module

public import BHFifthPublicStatement

import BHFifthTrace
import BHFifthCyclic
import BHFifthMoments
import BHFifthDistribution
import BHFifthAffine
import BHFifthFourier
import BHFifthSharpClasses
import BHFifthSharpDensity
import BHFifthSharpModes
import BHP12ModelOptimizer
import BHP12ClockImage

/-! Read back the printed statements in a proof-free vocabulary. The words
here are lists of actual units. The clock records use their inverse labels. -/

public section

namespace Butson.Fifth.Public

open Equiv Filter
open scoped Topology ComplexConjugate Classical
open Quintic DirectionLaw.Optimizer DirectionLaw.Exceptional.PowerTrace
open DirectionLaw.Exceptional.Words (Letter oldRun run single face to_original)
open DirectionLaw.Modes.Quintic (physicalUnit)

private theorem joint_image (π : Profile) : actions π = image π := by
  have read (w : List Letter) : word π w = fun x => (w.map physicalUnit).foldr (step π) x := by
    induction w with
    | nil => rfl
    | cons u w ih =>
      rw [word, ih]
      rfl
  ext g
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w.map physicalUnit.symm,?_⟩
    rw [read]
    simp
  · rintro ⟨w,rfl⟩
    exact ⟨w.map physicalUnit,(read _).symm⟩

private theorem fixed (f : Address → Address) : fixedCount f = hits f := by
  rw [fixedCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem joint_mass (r : ℕ) : jointMoment r = mass (image J) r := by
  classical
  let e : ↥(actions J) ≃ ↥(image J) :=
    Equiv.subtypeEquiv (Equiv.refl (Address → Address)) (fun x => by
      change x ∈ actions J ↔ x ∈ image J
      rw [joint_image])
  rw [through e]
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun k : ℕ => (k : ℝ)^r) (fixed x.val))

/-- The exact periods and fixed-mode counts of the first generator. -/
theorem cyclic_profile :
    periodic 1 = 25 ∧ periodic 5 = 5 * 56 ∧ periodic 10 = 10 * 32 ∧
    (∀ x : (F × F × F × F), Function.minimalPeriod (step J 1) x ∈ ({1, 5, 10} : Set ℕ)) ∧
    ∀ n : ℕ, fixedCount ((step J 1)^[n]) = if 10 ∣ n then 625 else if 5 ∣ n then 305 else 25 := by
  obtain ⟨a,b,c,d,e⟩ := Fifth.cyclic_profile
  exact ⟨a,b,c,d,fun n => (fixed _).trans (e n)⟩

/-- Full moments and anchored power ranks, including the empty word. -/
theorem power_moments :
    (∀ r : ℕ, R J r = (625 ^ r + 305 ^ r + 8 * 25 ^ r) / 10 ∧
      S J r = jointMoment r / 6635520 ∧
      ∀ o : Fin r → Index,
        R' J r o = (625 ^ r + 305 ^ r - 12 * 25 ^ r) / 10 + 1 ∧
        S' J r o = jointMoment r / 6635520 - (2 * 25 ^ r - 1)) ∧
    R J 1 = 113 ∧ S J 1 = 89 ∧ R J 2 = 48865 ∧ S J 2 = 24625 := by
  simp only [joint_mass]
  exact Fifth.power_moments

/-- The six labelled counts, and the extremal bound on all seeds. -/
theorem distribution :
    Nat.card (Subtype normalized) = 1296 ∧
    frequency 77 69 = 400 ∧ frequency 81 69 = 620 ∧ frequency 85 69 = 200 ∧
    frequency 89 69 = 50 ∧ frequency 113 89 = 25 ∧ frequency 145 145 = 1 ∧
    R J 1 - S J 1 = 24 ∧ ∀ π : Profile, 0 ≤ R π 1 - S π 1 ∧ R π 1 - S π 1 ≤ 24 :=
  Arrangement.distribution

/-- Exact counts in the two small orders and the lower bound outside them. -/
theorem order_cases :
    Nat.card {π : Subtype normalized // order π.val = 5} = 1 ∧
    Nat.card {π : Subtype normalized // order π.val = 10} = 25 ∧
    ∀ π : Subtype normalized, (order π.val = 5 ∧ π.val = fun _ => Equiv.refl F) ∨
      (order π.val = 10 ∧ ∃ k : F, ∃ σ : Perm F,
        ¬affine (π.val k) σ ∧ ∀ i, i ≠ k → π.val i = σ) ∨ 40 ≤ order π.val :=
  Arrangement.order_cases

/-- Exact number and description of the nonaffine permutations. -/
theorem double_orbit :
    Nat.card (Subtype nonaffine) = 100 ∧
    ∀ σ : Perm F, nonaffine σ ↔
      ∃ a b c d : F, a ≠ 0 ∧ c ≠ 0 ∧ ∀ x, σ x = a * swap 0 1 (c * x + d) + b := Fifth.double_orbit

private theorem inverse_eq : inverseSeed = inversion := by
  funext i
  by_cases e : i = 1
  · subst i
    simp [inverseSeed, inversion]
  simp [inverseSeed, inversion, e]

/-- The physical translation and phase identity for the inversion seed. -/
theorem inversion_change :
    (∀ x : F, inverseSeed 1 x = x⁻¹) ∧
    ∀ s a t y : F, matrix inverseSeed (s, a) (t, y) =
      ZMod.stdAddChar (a * 2) * matrix J (s, a) (t, y - 2) := by
  rw [inverse_eq]
  exact Fifth.inversion_change

/-- Maximal gap density and limiting rational share for the Fourier product. -/
theorem fourier_partner :
    (∀ (π : Profile) (r : ℕ),
      ((productRanks π r).1 : ℝ) - (productRanks π r).2 = (R π 1 - S π 1) * (5 ^ r) ^ 2 ∧
      625 * (((productRanks π r).1 : ℝ) - (productRanks π r).2) ≤ 24 * (25 * 5 ^ r) ^ 2) ∧
    ∀ π : Profile, π = J ∨ π = inverseSeed →
      (∀ r : ℕ, productRanks π r =
        (93 * (5 ^ r) ^ 2 + 20 * 5 ^ r, 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r)) ∧
      Tendsto (fun r => ((productRanks π r).2 : ℝ) / (productRanks π r).1) atTop (𝓝 (23 / 31)) := by
  rw [inverse_eq]
  exact Partner.fourier_partner

/-- The normalization changes one common input and independently rescales each output. -/
theorem normalization :
    ∀ π : Profile, ∃ ν : Subtype normalized, ∃ a : F → Fˣ, ∃ b : F → F,
      a 0 = 1 ∧ b 0 = 0 ∧
      (∀ i x, ν.val i x = (a i).val * π i ((π 0).symm x) + b i) ∧
      equivalent π ν.val ∧ order ν.val = order π ∧ R ν.val 1 = R π 1 ∧ S ν.val 1 = S π 1 :=
  Fifth.normalization

/-- Ordinary equivalence on the two physical matrix classes of small cyclic order. -/
theorem physical_classes :
    ∀ π : Profile,
      (order π = 5 ↔ equivalent (fun _ => Equiv.refl F) π) ∧ (order π = 10 ↔ equivalent J π) :=
  Fifth.physical_classes

/-- The limiting absolute gap on the remaining profiles is at most one fortieth. -/
theorem remaining_density :
    Tendsto (printedGap J) atTop (𝓝 (1 / 10 - 1 / 6635520)) ∧
    (1 / 40 : ℝ) < 1 / 10 - 1 / 6635520 ∧
    ∀ π : Profile, order π ≠ 10 → ∃ x : ℝ,
      Tendsto (printedGap π) atTop (𝓝 x) ∧ 0 ≤ x ∧ x ≤ 1 / 40 := Fifth.remaining_density

open DirectionLaw.Exceptional (Slot colour)
open DirectionLaw.Exceptional.Clock (place newSlot oldSlot shifts)
open DirectionLaw.Exceptional.Words.Sync (observed)

local notation "D" => DirectionLaw.Exceptional.F

private def shifted (x : Slot) : Slot := (x.1,1+x.2.1,x.2.2.1,x.2.2.2)

private def explicit (x : TestMode) : Slot := address x

private theorem physical : ∀ x : TestMode, address x =
    shifted (place (if x.1 then 2 else 3) x.2.1 1 x.2.2.val) := by
  change ∀ x : TestMode, explicit x =
    (shifted (place (if x.1 then 2 else 3) x.2.1 1 x.2.2.val))
  decide

private theorem in_test (x : TestMode) :
    address x = (shifted ∘ newSlot) (testAddress x) :=
  (physical x).trans (congrArg shifted (shifts _).2.symm)

private theorem shift_injective : Function.Injective (shifted ∘ newSlot) := by
  have left : Function.Injective shifted := by
    rintro ⟨t,i,h,d⟩ ⟨s,j,k,u⟩ e
    simp only [shifted, Prod.mk.injEq] at e
    have q : ∀ i j : D, 1+i = 1+j → i = j := by decide
    rw [e.1,q _ _ e.2.1,e.2.2.1,e.2.2.2]
  exact left.comp (Function.LeftInverse.injective (f := newSlot) (g := oldSlot)
    (fun x => (shifts x).1))

private theorem one_letter :
    ∀ b : Bool, ∀ w : Letter, ∀ j d : D,
      let a : D := if b then 2 else 3
      DirectionLaw.Exceptional.Clock.act colour w.val (shifted (place a j 1 d)) =
        shifted (place a (j-w.val) 1 (face a w.val j d)) := by decide

private theorem translate (xs : List Letter) (b : Bool) (j d : D) :
    let a : D := if b then 2 else 3
    oldRun xs (shifted (place a j 1 d)) = shifted (run xs (place a j 1 d)) := by
  intro a
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    have next : ∃ k z : D, run xs (place a j 1 d) = place a k 1 z := by
      obtain ⟨u,v⟩ := observed xs j 1 d (by decide)
      cases b
      · exact ⟨_,_,v⟩
      · exact ⟨_,_,u⟩
    obtain ⟨k,z,e⟩ := next
    simp only [oldRun,run,ih,e,single _ _ _ _ _ w.property (by decide : (1 : D) ≠ 0)]
    exact one_letter b w k z

private theorem on_test {g : Address → Address} (h : g ∈ image J) (x : TestMode) :
    g (address x) = (shifted ∘ newSlot) (g (testAddress x)) := by
  obtain ⟨xs,rfl⟩ := h
  rw [literal, exceptional_word]
  refine (congrArg (oldRun xs) (physical x)).trans ?_
  let z := place (if x.1 then 2 else 3) x.2.1 1 x.2.2.val
  change oldRun xs (shifted z) = shifted (newSlot (oldRun xs (oldSlot z)))
  rw [to_original, (shifts _).2]
  exact translate xs x.1 x.2.1 x.2.2.val

/-- The forty literal modes are distinct, invariant and sufficient to detect every word. -/
theorem forty_modes :
    Nat.card Probe = 40 ∧ Function.Injective address ∧
    (∀ g ∈ actions J, ∃ σ : Perm Probe, ∀ x, g (address x) = address (σ x)) ∧
    (∀ f ∈ actions J, ∀ g ∈ actions J, (∀ x, f (address x) = g (address x)) → f = g) ∧
    Nat.card ↥(actions J) = 5 * 6 ^ 4 * 4 ^ 5 ∧ 5 * 6 ^ 4 * 4 ^ 5 = (6635520 : ℕ) := by
  obtain ⟨size,inj,act,det,card,fact⟩ := Fifth.forty_modes
  rw [joint_image]
  refine ⟨size, ?_, ?_, ?_, card, fact⟩
  · intro x y e
    exact inj (shift_injective ((in_test x).symm.trans (e.trans (in_test y))))
  · intro g hg
    obtain ⟨σ,k⟩ := act g hg
    exact ⟨σ,fun x => (on_test hg x).trans
      ((congrArg (shifted ∘ newSlot) (k x)).trans (in_test (σ x)).symm)⟩
  · intro f hf g hg e
    exact det f hf g hg fun x =>
      shift_injective ((on_test hf x).symm.trans ((e x).trans (on_test hg x)))

end Butson.Fifth.Public
