module

public import BHT11DirectCharacters

public section

noncomputable section
namespace BHT11Direct.Ground
open BHT11Direct.Sectors

variable {q p r : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

omit [NeZero q] [NeZero p] in
theorem powers (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (qzero : (q : ZMod q) = 0) (r : ℕ) :
    ∀ i j, H q p r ζ η i j ^ q = 1 := by
  have red (n : ℕ) : ρ (n : ZMod q) = (n : ZMod p) := by
    induction n with
    | zero => rw [Nat.cast_zero,Nat.cast_zero,map_zero]
    | succ n ih => rw [Nat.cast_succ,Nat.cast_succ,map_add,map_one,ih]
  have clock : (q : ZMod p) = 0 := by rw [← red q,qzero,map_zero]
  intro i j
  simp only [H,Matrix.of_apply,mul_pow,χ.base.power,χ.clock.power,qzero,clock,
    zero_mul,χ.base.at_zero,χ.clock.at_zero,mul_one]

end BHT11Direct.Ground
