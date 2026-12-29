module

public import RFW8CircularBorderParity
import RFW8PrimeBankReadIdentity

public section

noncomputable section
namespace RF.Central11.CoefficientSaturation

open scoped BigOperators
open RF.CyclicRootRoles.At22.OneRepeatCircular
  (Terms evalTerms detTerms constantBuckets)

/-- In the actual two-correction border each of the two odd cofactor
banks has the same parity. This uses the integer coefficient identity,
not pointwise congruence of complex roots. -/
theorem w8_double_correction_parity {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11)
    (full main left right : Fin 5 → Terms)
    (entry : ∀ i, evalTerms q (full i) = 2*evalTerms q (main i)+
      11*evalTerms q (left i++right i))
    (zero : constantBuckets (detTerms 5 (w8TermBorder z a full))) :
    ∀ j, (w8CircularBank (detTerms 5 (w8TermBorder z a left)) j)%2 =
      (w8CircularBank (detTerms 5 (w8TermBorder z a right)) j)%2 := by
  let B (v : Fin 5 → Terms) := w8CircularBank (detTerms 5 (w8TermBorder z a v))
  let e := B (fun i => left i++right i)
  let m := B main
  let A (j : ZMod 11) : ℤ := 11*e j
  let C (j : ZMod 11) : ℤ := -2*m j
  have sc (n : ℤ) (f : ZMod 11 → ℤ) (k : ZMod 11) :
      read q (fun j => n*f j) k = (n : ℂ)*read q f k := by
    unfold read
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul]
    ring
  have h0 : read q A 0 = read q C 0 := by
    change read q (fun j => 11*e j) 0 = read q (fun j => (-2)*m j) 0
    rw [sc,sc,read_zero,read_zero,
      show (∑ j,e j)=0 from w8_term_border_sum_zero q z a _,
      show (∑ j,m j)=0 from w8_term_border_sum_zero q z a _]
    simp
  have zz : read q (B full) 1 = 0 := by
    rw [w8_read_circular_bank_one]
    exact (RF.CyclicRootRoles.At22.OneRepeatCircular.evalTerms_eq_zero_iff hq _).mpr zero
  have sp := w8_term_border_split hq z a full main (fun i => left i++right i) entry
  change read q (B full) 1 = 2*read q m 1+11*read q e 1 at sp
  rw [zz] at sp
  have h1 : read q A 1 = read q C 1 := by
    change read q (fun j => 11*e j) 1 = read q (fun j => (-2)*m j) 1
    rw [sc,sc]
    norm_num
    linear_combination -sp
  have eq := w8_bank_equal_of_two_reads hq A C h0 h1
  have ad := w8_term_border_append_bank hq z a left right
  intro j
  have eqj := congrFun eq j
  have adj := congrFun ad j
  change 11*e j = -2*m j at eqj
  change e j = B left j+B right j at adj
  rw [adj] at eqj
  change (B left j)%2 = (B right j)%2
  omega

end RF.Central11.CoefficientSaturation
end
