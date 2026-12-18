module

public import Mathlib.Algebra.Field.ZMod

/-!
# Two cyclic polynomial products

At the d-th step let k be T^d + T^(-d) in the cyclic group
algebra over the field of five elements. Start with 1 and multiply
by the same polynomial in k for each d from 1 to 14. The two
terminal vectors differ from the constant 3 only by a multiple of
the sum of all powers of T.
-/

public section

namespace ConductorDescent.Progression

/-- Coefficients in the cyclic time basis. -/
abbrev Coeffs := ZMod 29 → ZMod 5

/-- The identity vector in the cyclic algebra. -/
@[expose]
def initial (i : ZMod 29) : ZMod 5 := if i = 0 then 1 else 0

/-- Multiply by the sum of opposite powers at exponent d. -/
@[expose]
def turn (d : ZMod 29) (v : Coeffs) (i : ZMod 29) : ZMod 5 :=
  v (i - d) + v (i + d)

/-- Multiplication by 3k(k²+k+2)(k²−4). -/
@[expose]
def innerFactor (d : ZMod 29) (v : Coeffs) : Coeffs :=
  let a := turn d v
  let b := fun i => turn d a i + a i + 2 * v i
  let c := turn d b
  fun i => 3 * (turn d (turn d c) i - 4 * c i)

/-- Multiplication by (k+1)²(k²+2k+4). -/
@[expose]
def outerFactor (d : ZMod 29) (v : Coeffs) : Coeffs :=
  let a := turn d v
  let b := fun i => turn d a i + 2 * a i + 4 * v i
  let c := fun i => turn d b i + b i
  fun i => turn d c i + c i

/-- Successive multiplication starting at the identity. -/
@[expose]
def evolve (f : ZMod 29 → Coeffs → Coeffs) : ℕ → Coeffs
  | 0 => initial
  | n + 1 => f ((n : ZMod 29) + 1) (evolve f n)

private def digits (w : ℕ) (i : ZMod 29) : ZMod 5 := ↑((w / 5 ^ i.val) % 5)

private theorem recorded (f : ZMod 29 → Coeffs → Coeffs) (v : ℕ → ℕ)
    (hs : ∀ i, initial i = digits (v 0) i)
    (ht : ∀ n : Fin 14, ∀ i, f (↑n.val + 1) (digits (v n.val)) i =
      digits (v (n.val + 1)) i) : evolve f 14 = digits (v 14) := by
  suffices ∀ n ≤ 14, evolve f n = digits (v n) from this 14 le_rfl
  intro n hn
  induction n with
  | zero => exact funext hs
  | succ n ih =>
    rw [evolve, ih (by omega)]
    exact funext (ht ⟨n, by omega⟩)

/- The intermediate coefficient lists are packed in base five.
Each step, the initial list and the terminal list are checked. -/
private def innerList : ℕ → ℕ
  | 0 => 1
  | 1 => 118792057037353527394
  | 2 => 28783317067821319951
  | 3 => 30492505381206207602
  | 4 => 3359660112037441503
  | 5 => 68088254238627601983
  | 6 => 48310634649841595282
  | 7 => 81673590777186034260
  | 8 => 128101302910038218191
  | 9 => 116462117158493587891
  | 10 => 21118903505796669300
  | 11 => 82487185595255306912
  | 12 => 163611734771208514922
  | 13 => 168239074560477696572
  | 14 => 139698386192321777341
  | _ => 0

private def outerList : ℕ → ℕ
  | 0 => 1
  | 1 => 103116035461425782463
  | 2 => 4846436310280644752
  | 3 => 6152410124887525500
  | 4 => 177041731607280565473
  | 5 => 177478549459058553721
  | 6 => 59356429672671549932
  | 7 => 138486988030872309092
  | 8 => 148414957582556248740
  | 9 => 169579142226272737322
  | 10 => 25307561757089421452
  | 11 => 120583028793347746293
  | 12 => 9539473269810626404
  | 13 => 128369560930199431440
  | 14 => 186264514923095703122
  | _ => 0

theorem inner_coefficients : ∀ i, evolve innerFactor 14 i = 3 * initial i + 3 := by
  rw [recorded innerFactor innerList (by decide) (by decide +kernel)]
  decide

theorem outer_coefficients : ∀ i, evolve outerFactor 14 i = 3 * initial i + 4 := by
  rw [recorded outerFactor outerList (by decide) (by decide +kernel)]
  decide

end ConductorDescent.Progression
