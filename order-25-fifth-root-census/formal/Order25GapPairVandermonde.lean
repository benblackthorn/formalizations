module

public import Order25GapPairBucket
public import Order25GapPairResidual

public section

/- Invert the four nontrivial fifth-character rows by adjoining the row of the trivial
character and subtracting two reconstructed readings. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone tone_add tone_zero orth)

variable {K : Type} [Field K]

theorem reconstruct (σ : K →+* ℂ) (x : F → K) (t : F) :
    (∑ u : F, tone (-(u*t)) * sumAt σ x u) = 5 * σ (x t) := by
  unfold sumAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single t]
  · have same (u : F) : tone (-(u*t)) * (tone (u*t) * σ (x t)) = σ (x t) := by
      rw [← mul_assoc,← tone_add,neg_add_cancel,tone_zero,one_mul]
    simp [same,F,ZMod.card]
  · intro s _ ne
    calc
      _ = (∑ u : F, tone ((s-t)*u)) * σ (x s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_assoc,← tone_add]
        exact congrArg (fun z : F => tone z * σ (x s)) (by ring)
      _ = 0 := by rw [orth _ (sub_ne_zero.mpr ne),zero_mul]
  · simp

theorem all_freq_iff (σ : K →+* ℂ) (x : F → K) :
    (∀ u : F, u ≠ 0 → sumAt σ x u = 0) ↔ four x = (0,0,0,0) := by
  constructor
  · intro h
    have zero_read (t : F) : (5:ℂ) * σ (x t) = sumAt σ x 0 := by
      rw [← reconstruct σ x t,Finset.sum_eq_single 0]
      · rw [zero_mul,neg_zero,tone_zero,one_mul]
      · intro u _ ne
        rw [h u ne,mul_zero]
      · simp
    apply (four_zero x).mpr
    intro t
    apply σ.injective
    exact mul_left_cancel₀ (by norm_num : (5:ℂ) ≠ 0)
      ((zero_read t).trans (zero_read 4).symm)
  · intro h u hu
    rw [four_read σ x u hu,h]
    simp [evaluate]

theorem vanishing_four (σ : K →+* ℂ) (v : Ticket K) :
    (∀ u : F, u ≠ 0 → evaluate σ u v = 0) ↔ v = (0,0,0,0) := by
  rcases v with ⟨a,b,c,d⟩
  let x := fun t : F => if t=0 then a else if t=1 then b else if t=2 then c else
    if t=3 then d else 0
  have lit : four x = (a,b,c,d) := by
    have k0 : x 0 = a := by simp [x]
    have k1 : x 1 = b := by simp only [x,ite_eq_right (by decide : (1:F) ≠ 0),ite_true]
    have k2 : x 2 = c := by
      simp only [x,ite_eq_right (by decide : (2:F) ≠ 0),
          ite_eq_right (by decide : (2:F) ≠ 1),ite_true]
    have k3 : x 3 = d := by
      simp only [x,ite_eq_right (by decide : (3:F) ≠ 0),ite_eq_right (by decide : (3:F) ≠ 1),
        ite_eq_right (by decide : (3:F) ≠ 2),ite_true]
    have k4 : x 4 = 0 := by
      simp only [x,ite_eq_right (by decide : (4:F) ≠ 0),ite_eq_right (by decide : (4:F) ≠ 1),
        ite_eq_right (by decide : (4:F) ≠ 2),ite_eq_right (by decide : (4:F) ≠ 3)]
    simp only [four,k0,k1,k2,k3,k4,sub_zero]
  rw [← lit]
  constructor
  · intro h
    apply (all_freq_iff σ x).mp
    intro u hu
    rw [four_read σ x u hu]
    exact h u hu
  · intro h u hu
    rw [← four_read σ x u hu]
    exact (all_freq_iff σ x).mpr h u hu

/-- For each ordered row pair the five sums of velocity differences are equal. -/
@[expose]
def balanced (b : Bool) (X : Matrix Axis Axis K) : Prop :=
  ∀ i l, four (bucket b X i l) = (0,0,0,0)

theorem all_units (b : Bool) (σ : K →+* ℂ) (X : Matrix Axis Axis K) :
    (∀ u : F, u ≠ 0 → X ∈ eqs σ (board b u)) ↔ balanced b X := by
  constructor
  · intro h i l
    apply (vanishing_four σ _).mp
    exact fun u hu => (ticket_iff σ b u hu X).mp (h u hu) i l
  · intro h u hu
    apply (ticket_iff σ b u hu X).mpr
    exact fun i l => (vanishing_four σ _).mpr (h i l) u hu

theorem all_modes (b : Bool) (σ : K →+* ℂ) (X : Matrix Axis Axis K) :
    balanced b X ↔ ∀ u : F, u ≠ 0 →
      packed b u (pack (extend σ X)) = pack (extend σ X) := by
  rw [← all_units b σ X]
  constructor
  · exact fun h u hu => (eqs_iff_modes b u hu σ X).mp (h u hu)
  · exact fun h u hu => (eqs_iff_modes b u hu σ X).mpr (h u hu)

end LegendrePairs.Order25.FifthCensus.GapPair
end
