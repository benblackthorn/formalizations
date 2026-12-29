module

public import Cyc22L198RawTransfer

public section

namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual phase away Closure toClosure)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Row Poly varAt equation relationIdeal intoBefore rho After intoAfter base)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

theorem radial_kernel (p : Poly) :
    intoAfter c p = 0 ↔ ∃ l : ℕ, (varAt .radial)^l * p ∈ relationIdeal c := by
  change Ideal.Quotient.mk (away (rho c)) (intoBefore c p) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change (∃ l : ℕ, (intoBefore c (varAt .radial))^l * intoBefore c p = 0) ↔ _
  apply exists_congr
  intro l
  rw [← map_pow, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem pair_image :
    stretch c (varAt .base * varAt .radial) =
      algebraMap ℂ Ambient (factor c .radial) * (epsVar * gVar) := by
  rw [map_mul, map_base, pushSlot, mul_left_comm]; rfl

theorem powers (p : Poly) (n : ℕ) :
    (epsVar * gVar)^n * stretch c p ∈ graph c ↔
      (varAt .base * varAt .radial)^n * p ∈ relationIdeal c := by
  rw [← raw_iff c, map_mul, map_pow, pair_image,
    mul_pow (algebraMap ℂ Ambient (factor c .radial)) (epsVar * gVar),
    mul_assoc ((algebraMap ℂ Ambient (factor c .radial))^n), ← map_pow]
  exact (cancelScalar (graph c) _ (pow_ne_zero n (unit_factor c .radial)) _).symm

theorem after_base (p : Poly) :
    (∃ n : ℕ, (varAt .base * varAt .radial)^n * p ∈ relationIdeal c) ↔
      ∃ n : ℕ, (base c)^n * intoAfter c p = 0 := by
  have read (n : ℕ) :
      (base c)^n * intoAfter c p = 0 ↔
        ∃ l : ℕ, (varAt .radial)^l * ((varAt .base)^n * p) ∈ relationIdeal c := by
    change (intoAfter c (varAt .base))^n * intoAfter c p = 0 ↔ _
    rw [← map_pow, ← map_mul, radial_kernel]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (read n).mpr ⟨n, ?_⟩⟩
    rwa [mul_pow, mul_comm ((varAt .base)^n), mul_assoc] at hn
  rintro ⟨n, hn⟩
  obtain ⟨l, hl⟩ := (read n).mp hn
  refine ⟨n+l, ?_⟩
  have t := (relationIdeal c).mul_mem_left ((varAt .base)^l * (varAt .radial)^n) hl
  have e :
      (varAt .base * varAt .radial)^(n+l) * p =
        ((varAt .base)^l * (varAt .radial)^n) *
          ((varAt .radial)^l * ((varAt .base)^n * p)) := by
    rw [mul_pow, pow_add, pow_add]
    ac_rfl
  rw [e]
  exact t

theorem contracted (p : Poly) :
    stretch c p ∈ graphClosure (speed c) c.L (.inl c.I) ↔
      ∃ n : ℕ, (base c)^n * intoAfter c p = 0 := by
  rw [graph_iff, ← after_base]
  exact exists_congr (powers c p)

theorem exact_kernel (u : Ambient) :
    u ∈ graphClosure (speed c) c.L (.inl c.I) ↔
      toClosure (base c) (intoAfter c (shrink c u)) = 0 := by
  have h₀ := contracted c (shrink c u)
  rw [right] at h₀
  change _ ↔ Ideal.Quotient.mk (away (base c)) (intoAfter c (shrink c u)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact h₀

end
end RF.CyclicRootRoles.At22.FixChart
