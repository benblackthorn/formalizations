module

public import OAITensorLayout
public import WalshRank

import OAITensorLayoutBasic
import OAITensorPriceBasic
import WGeoBase
import WGeoBounds
import WSolution

/-! # Concrete applications of the copy and grid bounds -/

public section
noncomputable section

open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Examples

open Bridge

/-- The supply assertion in the definition of cost at a fixed positive tolerance. -/
@[expose] def SupplyAt {X : Type} (V : View X) (T : X → ℂ) (P ε : ℝ) : Prop :=
  ∀ᶠ t : ℕ in Filter.atTop,
    ∃ (I : Type) (_ : Fintype I) (Z : I → (Fin t → X) → ℂ),
      (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (ε * t) ∧
      (∀ i, ImageAt (fun z x y => ∀ a, V z (x a) (y a)) (Z i) ((P + ε) * t)) ∧
      tpow T t = ∑ i, Z i

/-- The fresh wire matches `v` with `u`. The two copies carry `i`. -/
@[expose] def copyFactor {I : Type} (v u g h i : I) : ℂ :=
  if v = u ∧ g = i ∧ h = i then 1 else 0

/-- On the unit square, the first edge supplies one shared bit at cost one.
Copying it to the other two vertices and matching the extra bits has
price at most three at tolerance one quarter. -/
theorem copy_applied :
    let a := xy 0 0
    let b := xy 0 1
    let c := xy 1 1
    let d := xy 1 0
    let L := (Layout.wire a b Bool).prod (Layout.shared ![a, b, c, d] Bool)
    let T := fun x : (Bool × Bool) × (Fin 4 → Bool) => wire Bool ℂ x.1
    Cost L.rel T 1 ∧
      (∀ (e : Bool) (q : Fin 4 → Bool), T ((e, e), q) = 1) ∧
      SupplyAt L.rel (fun x => T x * copyFactor (x.2 0) (x.2 1) (x.2 2) (x.2 3) x.1.1)
        3 (1 / 4) := by
  intro a b c d L T
  have hdist : dist a b = 1 := by norm_num [a, b, dist_xy]
  have hcost : Cost L.rel T 1 := by
    apply (cost_iff L T 1).mpr
    simpa only [hdist, bits_bool, mul_one] using
      (tp_wire a b Bool).pull
        ((Layout.wire a b Bool).local_fst (Layout.shared ![a, b, c, d] Bool))
  refine ⟨hcost, ?_, ?_⟩
  · intro e q
    simp [T, wire]
  have htour : halfTour a b c d = 2 := by
    norm_num [halfTour, a, b, c, d, dist_xy]
  have hmatch (x : (Bool × Bool) × (Fin 4 → Bool)) (hx : T x ≠ 0) : x.1.1 = x.1.2 := by
    by_contra h
    exact hx (by simp [T, wire, h])
  have hcopy :=
    WalshRank.Verified.copy ((Bool × Bool) × (Fin 4 → Bool)) Bool L T 1 a b c d
      (fun x => x.1.1) (fun x => x.1.2)
      (fun x => x.2 0) (fun x => x.2 1) (fun x => x.2 2) (fun x => x.2 3)
      (fun _ _ h => h.1.1 rfl) (fun _ _ h => h.1.2 rfl)
      (fun _ _ h => h.2 0 rfl) (fun _ _ h => h.2 1 rfl)
      (fun _ _ h => h.2 2 rfl) (fun _ _ h => h.2 3 rfl) hmatch hcost
      (1 / 4) (by norm_num)
  simp only [htour, bits_bool, mul_one, show (1 : ℝ) + 2 = 3 by norm_num] at hcopy
  exact hcopy

/-- A unit-length binary wire rules out the stated grid expansions with
price saving one half, decay parameter one, and constant two. -/
theorem grid_applied :
    let W : Wires Plane :=
      { E := Unit, src := fun _ => xy 0 0, dst := fun _ => xy 0 1, alphabet := fun _ => Bool }
    W.cost = 1 ∧
      ¬ (∃ r₀ : ℕ, ∀ r m : ℕ, r₀ ≤ r → r ≤ m →
        ∃ (H I : Type) (_ : Fintype H) (_ : Nonempty H) (_ : Fintype I) (_ : Nonempty I)
          (Z : I → (H → W.Index) → ℂ) (P : I → ℝ) (b : I → ℕ),
          Fintype.card H = r * m ∧ bits I ≤ (r : ℝ) ^ 2 ∧
          (∀ i, Cost (fun z x y => ∀ j, wireView W z (x j) (y j)) (Z i) (P i)) ∧
          (∀ x, ∑ i, Z i x = ∏ j, W.tensor ℂ (x j)) ∧
          (∀ i, P i ≤ (W.cost - 1 / 2) * r * m + 2 * m / r * b i) ∧
          (∀ i x, ‖Z i x‖ ≤ (2 : ℝ) ^ ((2 : ℝ) * r * m - m * b i))) := by
  intro W
  refine ⟨by norm_num [W, Wires.cost, bits_bool, dist_xy], ?_⟩
  simpa only [one_mul] using
    WalshRank.Verified.grid W 2 1 (1 / 2) (by norm_num) zero_lt_one (by norm_num)

end WalshRank.Examples
