module

public import Order25GapPairLapForm
import Mathlib.Algebra.Field.ZMod

public section

/- The visible one-clock gate uses the true double return; there
   is no premise that either half of a two-lane orbit closes alone. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The costs of the two successive passages linked by the exceptional permutation cancel. -/
@[expose]
def Paid (d : Sheet) : Prop :=
  ∀ s r p : F, p ≠ 0 → lap d s r p + lap d s (Gauge.spin s r) p = 0

/-- Four single-passage tests and one paired test constrain the five higher coefficients. -/
def FiveReads (b : Eight) : Prop :=
  charge b 0 1 1=0 ∧ charge b 0 4 1=0 ∧ charge b 0 2 1=0 ∧
  charge b 0 1 2=0 ∧ charge b 1 1 1+charge b 1 2 1=0

theorem tests_required (b : Eight) (h : Paid (normal b)) : FiveReads b := by
  have single (r p : F) (hp : p ≠ 0) : charge b 0 r p=0 := by
    have e := h (0+1) r p hp
    have fixed : Gauge.spin (0+1) r=r :=
      (Gauge.spin_law (0+1) r).2.1.mpr (Or.inl (zero_add _))
    rw [fixed,lap_polynomial,← two_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by decide)
  have jump : Gauge.spin (1+1) 1 = 2 := by decide
  have dbl := h (1+1) 1 1 one_ne_zero
  rw [jump,lap_polynomial,lap_polynomial] at dbl
  exact ⟨single 1 1 one_ne_zero,single 4 1 one_ne_zero,single 2 1 one_ne_zero,
    single 1 2 (by decide),dbl⟩

private def centerFee (c e f r : F) := 2*c*r^2+e*r^3+2*r^4*f

private theorem three_reads : ∀ c e f : F,
    centerFee c e f 1=0 → centerFee c e f 4=0 → centerFee c e f 2=0 →
    c=0 ∧ e=0 ∧ f=0 := by decide

theorem test_extract (b : Eight) (h : FiveReads b) : b = lift3 (keep3 b) := by
  obtain ⟨first,second,third,fourthRead,pairRead⟩ := h
  have read (r : F) : charge b 0 r 1 = centerFee b.c24 b.c33 (b.c42+b.c44) r := by
    unfold charge centerFee
    ring
  rw [read] at first second third
  obtain ⟨c,e,sum⟩ := three_reads _ _ _ first second third
  have fourthTest : ∀ f h : F, f+h=0 → (2:F)*1^4*(f*2^2+h*2^4)=0 → f=0 ∧ h=0 := by decide
  unfold charge at fourthRead
  rw [c,e] at fourthRead
  have keep : 2*(1:F)^4*(b.c42*2^2+b.c44*2^4)=0 := by
    calc
      _ = 2*(0+b.c44*0^2)*1^2*2^4 + (0+4*b.c43*0)*1^3*2^3 +
        (2:F)*1^4*(b.c42*2^2+b.c44*2^4) := by ring
      _ = 0 := fourthRead
  obtain ⟨f,h⟩ := fourthTest _ _ sum keep
  have last : ∀ g : F, 4*g*1*1^3*1^3 + 4*g*1*2^3*1^3=0 → g=0 := by decide
  have g : b.c43=0 := by
    apply last
    unfold charge at pairRead
    rw [c,e,f,h] at pairRead
    simpa only [zero_mul,mul_zero,add_zero,zero_add] using pairRead
  change Eight.mk b.c22 b.c23 b.c24 b.c32 b.c33 b.c42 b.c43 b.c44 =
    Eight.mk b.c22 b.c23 0 b.c32 0 0 0 0
  rw [c,e,f,g,h]

theorem shifted_free (z : Params) (s r p : F) : lap (small z) s r p = 0 := by
  have h := lap_polynomial (lift3 z) (s-1) r p
  rw [lift_eq,sub_add_cancel] at h
  rw [h]
  simp [charge,lift3]

theorem gate_iff (b : Eight) :
    Paid (normal b) ↔ b = lift3 (keep3 b) := by
  constructor
  · exact fun h => test_extract b (tests_required b h)
  · intro h s r p _
    rw [h,lift_eq,shifted_free,shifted_free,zero_add]

theorem exact_gate (b : Eight) : Paid (normal b) ↔ FiveReads b :=
  ⟨tests_required b,fun h => (gate_iff b).mpr (test_extract b h)⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
