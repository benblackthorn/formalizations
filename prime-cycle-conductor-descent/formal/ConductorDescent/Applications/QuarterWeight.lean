module

public import ConductorDescent.Applications.QuarterSignal

/-!
# Weighted digit comparisons

The weights sum to zero modulo 2^40 on each pentagon.
Hence a pooled charge difference has weight zero. Evaluation
at column lag zero gives an additive constraint on the
autocorrelations of the individual subcolumns.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Grid

/-- Arithmetic for the scalar digit comparisons. -/
abbrev Value := ZMod (2^40)

/-- A coefficient on the digit group. -/
@[expose]
def tone (w : ℕ → ℕ) (d : Digit 5) : Value := w d.val

/-- Cancellation on each of the five classes of digits. -/
@[expose]
def Balanced (w : ℕ → ℕ) : Prop :=
  ∀ d : Fin 5, (∑ j ∈ Finset.range 5, tone w (↑(j*5+d.val))) = 0

/-- A linear combination of the digit coefficients. -/
@[expose]
def measure (w : ℕ → ℕ) (f : Digit 5 → ℤ) : Value := ∑ d, tone w d * (f d : Value)

/-- The weighted correlation of two signed subcolumns. -/
@[expose]
def scalar (w : ℕ → ℕ) (a b : Digit 5 → ℤ) := measure w (Parity.corr a b)

variable {w : ℕ → ℕ}

private theorem zero_of_balanced (hw : Balanced w) {f : Digit 5 → ℤ}
    (h : ∀ d e, 5*d = 5*e → f d = f e) : measure w f = 0 := by
  rw [measure, cyclic_sum, segments, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he (j : ℕ) : f (↑(j*5+i)) = f i := by
    apply h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_left_comm,
      show (5 : Digit 5)*5 = 0 by decide, mul_zero, zero_add]
  simp_rw [he]
  rw [← Finset.sum_mul, hw ⟨i,Finset.mem_range.mp hi⟩, zero_mul]

variable {m : ℕ} [NeZero m]

theorem joint (hw : Balanced w) {F G : Frame 5 m} (h : Linked F G) (j k : ZMod m) :
    measure w (fun d => charge F j d - charge F k d) +
      measure w (fun d => charge G j d - charge G k d) = 0 := by
  have hh := zero_of_balanced hw (f := fun d => charge F j d - charge F k d +
    (charge G j d - charge G k d)) (h j k)
  simpa only [measure, Int.cast_add, mul_add, Finset.sum_add_distrib] using hh

private theorem single (w : ℕ → ℕ) (F : Frame 5 (2*m)) :
    measure w (fun d => charge F 0 d - charge F m d) =
      (∑ j ∈ Finset.range m, scalar w (signal F j) (signal F j)) - 25*tone w 0 := by
  have he : (∑ d, tone w d * ((25*mark d : ℤ) : Value)) = 25*tone w 0 := by
    simp [mark, mul_comm]
  unfold scalar
  simp only [measure, at_origin, Int.cast_sub, Int.cast_sum, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, he]
  rw [Finset.sum_comm]

theorem combined (hw : Balanced w) {F G : Frame 5 (2*m)} (h : Linked F G) :
    (∑ j ∈ Finset.range m, scalar w (signal F j) (signal F j)) +
      (∑ j ∈ Finset.range m, scalar w (signal G j) (signal G j)) = 50*tone w 0 := by
  have hh := joint hw h 0 m
  rw [single, single] at hh
  apply sub_eq_zero.mp
  rw [← hh]
  ring

end ConductorDescent.Pentagon.Quarter
