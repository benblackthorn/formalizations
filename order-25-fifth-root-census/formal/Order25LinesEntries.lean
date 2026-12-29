module

public import Order25LinesPhysical
public import Order25LinesTone

/-! Check the entry relation for the identity and composition of ordinary equivalences. -/

public section

namespace LegendrePairs.Order25.Lines

open scoped ComplexConjugate

/-- Evaluate every exponent at the primary fifth root. -/
@[expose]
noncomputable def table (X : Expo) : Square := fun i j => tone (X i j)

/-- The character sum of the difference of any two distinct rows vanishes. -/
@[expose]
def Bands (X : Expo) : Prop :=
  ∀ i t, i ≠ t → (∑ j, tone (X i j - X t j)) = 0

/-- Relabelling the rows and columns gives the chart matrix up to fifth-root rephasings. -/
@[expose]
def Decodes (H : Square) (B : Chart) : Prop :=
  ∃ (R S : Equiv.Perm Axis) (a b : Axis → F),
    ∀ i j, H (R i) (S j) = tone (A B i j + a i + b j)

theorem conj_fifth : conj fifth = fifth⁻¹ := by
  have h : conj (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ)) := by
    simp [neg_div, map_ofNat]
  unfold fifth
  rw [← Complex.exp_conj,h,Complex.exp_neg]

theorem conj_tone (x : F) : conj (tone x) = tone (-x) := by
  have h : conj (tone x) = (tone x)⁻¹ := by
    change conj (fifth ^ x.val) = (fifth ^ x.val)⁻¹
    rw [map_pow,conj_fifth,inv_pow]
  rw [h]
  apply mul_left_cancel₀ (tone_ne_zero x)
  rw [mul_inv_cancel₀ (tone_ne_zero x),tone_inv]

theorem tone_unit (x : F) : tone x * conj (tone x) = 1 := by
  rw [conj_tone,tone_inv]

theorem tone_sub (x y : F) : tone (x-y) = tone x * conj (tone y) := by
  rw [sub_eq_add_neg,tone_add,conj_tone]

theorem axis_card : Fintype.card Axis = 25 := by
  simp [Axis,F,ZMod.card]

theorem gram_bands (X : Expo) : Gram (table X) ↔ Bands X := by
  constructor
  · intro h i t hi
    simpa only [ite_eq_right hi,table,tone_sub] using h i t
  · intro h i t
    by_cases hi : i=t
    · subst t
      simp [table,tone_unit]
    · rw [ite_eq_right hi]
      simpa only [tone_sub,table] using h i t hi

theorem actual_entries {H : Square} (h : Butson H) :
    ∃ X : Expo, H = table X ∧ Bands X := by
  classical
  have he (i j : Axis) : ∃ t, tone t = H i j := tone_onto _ (h.1 i j)
  let X := fun i j => Classical.choose (he i j)
  have hh : H = table X := by
    funext i j
    exact (Classical.choose_spec (he i j)).symm
  exact ⟨X,hh,(gram_bands X).mp (hh ▸ h.2)⟩

theorem normal_bands {X : Expo} (h : Bands X) : Bands (normal X) := by
  intro i t hit
  calc
    _ = (∑ j, tone (X i j - X t j)) * tone (X t (0,0) - X i (0,0)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← tone_add]
      exact congrArg tone (by unfold normal; ring)
    _ = 0 := by rw [h i t hit,zero_mul]

theorem row_distinct {X : Expo} (h : Bands X) {i t : Axis}
    (he : ∀ j, X i j = X t j) : i = t := by
  by_contra hi
  have hx := h i t hi
  simp [he,tone_zero] at hx

theorem gain_difference {X Y : Expo} {a b : Axis → ℂ}
    (h : ∀ i j, tone (Y i j) = tone (X i j) * a i * b j)
    (i j : Axis) : tone (Y i j - X i j) = a i * b j := by
  rw [sub_eq_add_neg,tone_add,h]
  calc
    _ = (tone (X i j)*tone (-(X i j)))*(a i*b j) := by ring
    _ = _ := by rw [tone_inv,one_mul]

theorem gain_split {X Y : Expo} {a b : Axis → ℂ}
    (h : ∀ i j, tone (Y i j) = tone (X i j) * a i * b j) :
    ∃ α β : Axis → F, ∀ i j, Y i j = X i j + α i + β j := by
  let d := fun i j => Y i j - X i j
  have corner (i j : Axis) : d i j + d (0,0) (0,0) = d i (0,0) + d (0,0) j := by
    apply tone_inj
    simp only [tone_add,d,gain_difference h]
    ring
  refine ⟨(fun i => d i (0,0)),(fun j => d (0,0) j-d (0,0) (0,0)),?_⟩
  intro i j
  calc
    _ = X i j + (d i j + d (0,0) (0,0)) - d (0,0) (0,0) := by unfold d; ring
    _ = _ := by rw [corner]; ring

/-- Fixed ordered row and column maps on the actual entries.
    The gains need not themselves be character values. -/
theorem fixed_entries (B C : Chart) (R S : Equiv.Perm Axis) :
    (∃ a b : Axis → ℂ, UnitGain a ∧ UnitGain b ∧
      ∀ i j, table (A C) i j = table (A B) (R i) (S j) * a i * b j) ↔
    ∃ α β : Axis → F, Pull B C R S α β := by
  constructor
  · rintro ⟨a,b,_,_,h⟩
    exact gain_split (X := fun i j => A B (R i) (S j)) (Y := A C) (a := a) (b := b) h
  · rintro ⟨α,β,h⟩
    refine ⟨fun i => tone (α i),fun j => tone (β j),
      fun i => tone_unit (α i),fun j => tone_unit (β j),?_⟩
    intro i j
    change tone (A C i j) = tone (A B (R i) (S j)) * tone (α i) * tone (β j)
    rw [h i j,tone_add,tone_add]

namespace Orbit

theorem ordinary_id (B : Chart) : Ordinary B B := by
  refine ⟨Equiv.refl _,Equiv.refl _, (fun _ => 0),(fun _ => 0),?_⟩
  intro i j
  simp

theorem ordinary_comp {B C D : Chart} (h : Ordinary B C) (k : Ordinary C D) :
    Ordinary B D := by
  obtain ⟨R,S,a,b,h⟩ := h
  obtain ⟨P,Q,c,d,k⟩ := k
  refine ⟨P.trans R,Q.trans S,(fun i => a (P i)+c i),(fun j => b (Q j)+d j),?_⟩
  intro i j
  rw [k i j,h (P i) (Q j)]
  simp only [Equiv.trans_apply]
  ring

end Orbit

end LegendrePairs.Order25.Lines
