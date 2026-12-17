module

public import PolynomialSums
import PSRare

/-! Conditional bounds for the affine dimension of monochromatic sumsets. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- A monochromatic sumset gives a splitting with zero bilinear form.
Above the ambient dimension the event is empty. -/
private theorem rare_spanMono {n D k r b : ℕ}
    (hsplit : r ≤ n → Rare (fun f : Coeff n D =>
      SpanSplit k r (fun x y => eval f (x + y) + 0)) b) :
    Rare (SpanMono (n := n) (D := D) k r) b := by
  by_cases hr : r ≤ n
  · refine rare_of_imp (hsplit hr) ?_ le_rfl
    rintro f ⟨A, B, c, hA, hB, hspan, hconst⟩
    refine ⟨A, B, 0, fun _ => c, 0, hA, hB, hspan, ?_⟩
    intro x hx y hy
    simp [hconst x hx y hy]
  · have : IsEmpty {f : Coeff n D // SpanMono k r f} := by
      constructor
      rintro ⟨_, A, B, _, _, _, ⟨x₀, _, y₀, _, hdim⟩, _⟩
      apply hr
      refine hdim.trans ?_
      simpa only [V, Module.finrank_pi, Fintype.card_fin] using
        (sideDirections A x₀ ⊔ sideDirections B y₀).finrank_le
    rw [Rare, Nat.card_of_isEmpty, Nat.zero_mul]
    exact Nat.zero_le _

private theorem localization_exponent {T L k d b : ℕ} (hb : T * b ≤ k ^ (d + 1)) :
    T * (b + L * k ^ (d + 1)) ≤ ((T * L + 1) * k + 1) * k ^ d := by
  calc
    T * (b + L * k ^ (d + 1)) = T * b + T * L * k ^ (d + 1) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    _ ≤ k ^ (d + 1) + T * L * k ^ (d + 1) := Nat.add_le_add_right hb _
    _ = (T * L + 1) * k * k ^ d := by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.pow_succ', Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Conditional on the existence of a monochromatic sumset at entropy k,
the probability that one has affine dimension greater than Ck is at most 2^(-b). -/
theorem localization_of_bounds (ht : SpanTail) (hl : ∀ d : ℕ, 2 ≤ d → FlatWitness d) :
    Localization := by
  intro d hd
  obtain ⟨T, hT, htail⟩ := ht d hd
  obtain ⟨L, hL, hflat⟩ := hl d hd
  let C := T * L + 1
  have hTC : T ≤ C := (Nat.le_mul_of_pos_right T hL).trans (Nat.le_succ _)
  have hC : 0 < C := hT.trans_le hTC
  refine ⟨C, hC, ?_⟩
  intro n k b hk hkn hn hb
  have lower := hflat n k hk hkn
  refine ⟨Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le lower), ?_⟩
  have upper : Rare (SpanMono (n := n) (D := d + 1) k (C * k + 1))
      (b + L * k ^ (d + 1)) := by
    apply rare_spanMono
    intro hr
    have hkr := (Nat.le_mul_of_pos_left k hC).trans (Nat.le_succ _)
    exact htail n k (C * k + 1) _ hk hkr hr ((Nat.mul_le_mul_right n hTC).trans hn)
      (localization_exponent ((Nat.mul_le_mul_right b hTC).trans hb)) (fun _ _ => 0)
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (L * k ^ (d + 1))) ?_ (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_trans upper lower

end PolynomialSums
