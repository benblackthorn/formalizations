module

public import ConductorDescent.Interval.CubicColumns

/-!
# Linear forms on the high digit variables

Use a different bit for the carry and for each of the
two moment slots at every spot. Taking a dot product
with an assignment evaluates a linear form.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift Finset

/-- Bit zero denotes the carry, followed by the two tables of moments. -/
@[expose]
def code : Key → ℕ
  | none => 0
  | some (sq,s) => 1 + (((sq.toNat*2+s.side.toNat)*3+s.time.val)*2+
      s.upper.toNat)*7+s.colour.val

/-- The full list of variables, including inactive ones. -/
@[expose]
def slots : List Key :=
  none :: [false,true].flatMap fun sq => spots.map fun s => some (sq,s)

theorem mem_slots (k : Key) : k ∈ slots := by
  rcases k with _ | ⟨(_|_),⟨(_|_),x,(_|_),c⟩⟩ <;> simp [slots,spots]

private theorem distinct : Function.Injective code := by
  rintro (_|⟨(_|_),⟨(_|_),x,(_|_),c⟩⟩) (_|⟨(_|_),⟨(_|_),y,(_|_),d⟩⟩) h <;>
    simp [code] at h ⊢ <;> omega

/-- One positive coefficient. -/
@[expose]
def unit (i : ℕ) : Pack := ⟨2^i,0⟩

/-- Evaluate a packed linear form. -/
@[expose]
def eval (v : Key → F) (p : Pack) := ∑ k, Pack.read (code k) p * v k

theorem eval_reader (v : Key → F) : Reader (eval v) := by
  constructor
  · simp only [eval,Pack.read_zero,zero_mul,sum_const_zero]
  · intro p
    simp only [eval,Pack.read_neg,neg_mul,sum_neg_distrib]
  intro p q
  simp only [eval,Pack.read_add,add_mul,sum_add_distrib]

theorem eval_unit (v : Key → F) (k : Key) : eval v (unit (code k)) = v k := by
  have e (j : Key) : Pack.read (code j) (unit (code k)) = if k = j then 1 else 0 := by
    simp only [Pack.read,unit,Nat.testBit_two_pow,decide_eq_true_eq,distinct.eq_iff]
    simp
  simp only [eval,e,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]

end ConductorDescent.Interval.Cubic
