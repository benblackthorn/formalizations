module

public import Cyc22OneRepeatCircularDet
public import RFCentralPrimeParseval

public section

noncomputable section
namespace RF.Central11.CoefficientSaturation

open scoped BigOperators
open RF.CyclicRootRoles.At22.OneRepeatCircular (Terms bucket evalTerms)

/-- The old native list's exact eleven signed integer residue buckets. -/
@[expose] def w8CircularBank (a : Terms) (v : ZMod 11) : ℤ :=
  bucket a ⟨v.val,v.val_lt⟩

/-- All character evaluations agree with the actual historical term list.
The private old eval_buckets proof is read locally, not assumed. -/
theorem w8_read_circular_bank (q : ℂ) (a : Terms) (k : ZMod 11) :
    read q (w8CircularBank a) k = evalTerms (q ^ k.val) a := by
  let w := q ^ k.val
  have eb : evalTerms w a = ∑ i : Fin 11, (bucket a i : ℂ) * w ^ i.val := by
    induction a with
    | nil => simp [evalTerms, bucket]
    | cons p tail ih =>
      let j : Fin 11 := ⟨p.1 % 11, Nat.mod_lt _ (by decide)⟩
      have split (i : Fin 11) :
          (bucket (p :: tail) i : ℂ) * w ^ i.val =
            (if i = j then (p.2 : ℂ) * w ^ j.val else 0) +
              (bucket tail i : ℂ) * w ^ i.val := by
        by_cases h : i = j
        · subst i
          simp [bucket, j, Int.cast_add, add_mul]
        · have ne : p.1 % 11 ≠ i.val := fun e => h (Fin.ext e.symm)
          simp [bucket, ne, h]
      change (p.2 : ℂ) * w ^ j.val + evalTerms w tail = _
      simp_rw [split]
      rw [Finset.sum_add_distrib, ← ih]
      congr 1
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ h
        simp [h]
      · simp
  rw [eb]
  let e : Fin 11 ≃ ZMod 11 := (ZMod.finEquiv 11).toEquiv
  unfold read character
  symm
  apply Fintype.sum_equiv e
  intro i
  change (bucket a i : ℂ) * w ^ i.val = w ^ i.val * (bucket a i : ℂ)
  exact mul_comm _ _

theorem w8_read_circular_bank_one (q : ℂ) (a : Terms) :
    read q (w8CircularBank a) 1 = evalTerms q a := by
  rw [w8_read_circular_bank, show (1 : ZMod 11).val = 1 by decide, pow_one]

theorem w8_read_circular_bank_zero (q : ℂ) (a : Terms) :
    read q (w8CircularBank a) 0 = evalTerms (1 : ℂ) a := by
  rw [w8_read_circular_bank, show (0 : ZMod 11).val = 0 by decide, pow_zero]

end RF.Central11.CoefficientSaturation
end
