module

public import BHT10PrimePlane
public import BHT10PairReal

public section

/- Original difference equations, with the row direction (top a, bottom b). -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Fourier
open Physical

variable {p : ℕ} [Fact p.Prime]

/-- Vanishing mixed character sum for each upper and lower row pair. -/
@[expose] def valid (A B : Sheet p) : Prop :=
  ∀ a b : ZMod p, (∑ j : ZMod p,
    mark (a * j - b * j⁻¹) * ((A a j : ℂ) - (B b j : ℂ))) = 0

private theorem valid_data (A B : Sheet p) : valid A B ↔ leftData A = rightData B := by
  have e (a b : ZMod p) : (∑ j : ZMod p,
      mark (a * j - b * j⁻¹) * ((A a j : ℂ) - (B b j : ℂ))) =
        leftData A a b - rightData B a b := by
    rw [leftData, rightData, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_eq_add_neg (a * j), mark_add, mul_neg]
    ring
  constructor
  · intro h
    funext a b
    exact sub_eq_zero.mp ((e a b).symm.trans (h a b))
  · intro h a b
    rw [e, h, sub_self]

theorem valid_read (A B : Sheet p) : valid A B ↔ leftRead A = rightRead B := by
  rw [valid_data]
  constructor
  · intro h
    funext x
    rcases x with ⟨j, k⟩
    apply mul_left_cancel₀ (denom p)
    rw [← plane_left, ← plane_right, h]
  · intro h
    apply plane_injective
    funext j k
    rw [plane_left, plane_right, h]

private theorem left_flip (A : Sheet p) (x : ZMod p × ZMod p) :
    leftRead A (R x) = conj (leftRead A x) := by
  rcases x with ⟨j, k⟩
  change wave (fun a => A a j) (j - (2 * j - k)) = conj (wave (fun a => A a j) (j - k))
  rw [show j - (2 * j - k) = -(j - k) by ring, wave_neg]

private theorem right_flip (B : Sheet p) (x : ZMod p × ZMod p) :
    rightRead B (S x) = conj (rightRead B x) := by
  rcases x with ⟨j, k⟩
  change wave (fun b => B b k) (((2 * k⁻¹ - j⁻¹)⁻¹)⁻¹ - k⁻¹) =
    conj (wave (fun b => B b k) (j⁻¹ - k⁻¹))
  rw [inv_inv, show 2 * k⁻¹ - j⁻¹ - k⁻¹ = -(j⁻¹ - k⁻¹) by ring, wave_neg]

theorem read_rule {A B : Sheet p} (h : valid A B) : rule (leftRead A) := by
  intro x
  refine ⟨left_flip A x, ?_⟩
  rw [(valid_read A B).mp h, right_flip]

theorem left_inj : Function.Injective (leftRead (p := p)) := by
  intro A C h
  funext a j
  have e : wave (fun b => A b j) = wave (fun b => C b j) := by
    funext d
    simpa only [leftRead, sub_sub_cancel] using congrFun h (j, j - d)
  have f := congrArg profile e
  rw [profile_wave, profile_wave] at f
  exact congrFun f a

theorem right_inj : Function.Injective (rightRead (p := p)) := by
  intro B C h
  funext b k
  have e : wave (fun a => B a k) = wave (fun a => C a k) := by
    funext d
    simpa only [rightRead, inv_inv, add_sub_cancel_right] using
      congrFun h ((d + k⁻¹)⁻¹, k)
  have f := congrArg profile e
  rw [profile_wave, profile_wave] at f
  exact congrFun f b

/-- Recover each upper column by Fourier inversion along ordinary differences. -/
def recoverLeft (w : mixed (ZMod p)) : Sheet p :=
  fun a j => profile (fun d => w.val (j, j - d)) a

/-- Recover each lower column by Fourier inversion along reciprocal differences. -/
def recoverRight (w : mixed (ZMod p)) : Sheet p :=
  fun b k => profile (fun d => w.val ((d + k⁻¹)⁻¹, k)) b

theorem left_back (w : mixed (ZMod p)) : leftRead (recoverLeft w) = w.val := by
  funext x
  rcases x with ⟨j, k⟩
  let g : ZMod p → ℂ := fun d => w.val (j, j - d)
  have h (d : ZMod p) : g (-d) = conj (g d) := by
    have e := (obeys w (j, j - d)).1
    change w.val (j, 2 * j - (j - d)) = conj (g d) at e
    rw [show 2 * j - (j - d) = j - (-d) by ring] at e
    exact e
  change wave (profile g) (j - k) = w.val (j, k)
  rw [wave_profile g h]
  change w.val (j, j - (j - k)) = _
  rw [sub_sub_cancel]

theorem right_back (w : mixed (ZMod p)) : rightRead (recoverRight w) = w.val := by
  funext x
  rcases x with ⟨j, k⟩
  let g : ZMod p → ℂ := fun d => w.val ((d + k⁻¹)⁻¹, k)
  have h (d : ZMod p) : g (-d) = conj (g d) := by
    have e := (obeys w ((d + k⁻¹)⁻¹, k)).2
    change w.val ((2 * k⁻¹ - ((d + k⁻¹)⁻¹)⁻¹)⁻¹, k) = conj (g d) at e
    rw [inv_inv, show 2 * k⁻¹ - (d + k⁻¹) = -d + k⁻¹ by ring] at e
    exact e
  change wave (profile g) (j⁻¹ - k⁻¹) = w.val (j, k)
  rw [wave_profile g h]
  change w.val (((j⁻¹ - k⁻¹) + k⁻¹)⁻¹, k) = _
  rw [sub_add_cancel, inv_inv]

end BHT10.Fourier
