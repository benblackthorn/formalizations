module

public import ConductorDescent.Interval.ThirdPacked

/-!
# Reading the base-256 product

At the first nonidentity lag the three ordered products are
the first row against the second, the second against the
third, and the third against the first.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Extract one coefficient from the reduced integer. -/
@[expose]
def digit (n : ℕ) (i : Fin 7) : ℕ := n % modulus / unit i % 256

private theorem decode {n : ℕ} {f : Fin 7 → ℕ} (eq : n ≡ pack f [MOD modulus])
    (bound : ∀ i, f i ≤ 243) : digit n = f := by
  have src : pack f = f 0 + (f 1 * 256 + (f 2 * 65536 + (f 3 * 16777216 +
      (f 4 * 4294967296 + (f 5 * 1099511627776 + f 6 * 281474976710656))))) := by
    rw [pack, ← total_eq]
    change f 0 * 1 + _ = _
    rw [mul_one]
    rfl
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  have e := bound 4
  have g := bound 5
  have h := bound 6
  have small : pack f < modulus := by
    change pack f < 72057594037927935
    omega
  funext i
  rw [digit, eq, Nat.mod_eq_of_lt small]
  fin_cases i <;> norm_num [unit] <;> omega

/-- Pack the four displayed coordinates in the chosen order. -/
@[expose]
def addFour (p : Digits.Triple) (r : Row) (pr : Nine.Triple → ℕ)
    (f : Fin 7 → ℕ) : ℕ :=
  pr r.1 * f 0 + pr r.2.1 * f (layout p).1 + pr r.2.2.1 * f (layout p).2.1 +
    pr r.2.2.2 * f (layout p).2.2

/-- The three products whose sum gives the seven cyclic coefficients. -/
@[expose]
def product (p : Digits.Triple) (r : Row) : ℕ :=
  let forward := fun pr => addFour p r pr unit
  let back := fun pr => addFour p r pr (fun i => unit (-i))
  forward Prod.fst * back (fun z => z.2.1) + forward (fun z => z.2.1) * back (fun z => z.2.2) +
    forward (fun z => z.2.2) * back Prod.fst

variable {A : Grid} {D : Strip} {p : Digits.Triple}

theorem product_read (a : Frame 9 (counts p 1) A D) (v : Valid p) :
    digit (product p (read D p)) = mass D (Multiplicative.ofAdd 1) := by
  apply decode _ (bounded a _)
  have ins (y : Nine.Three) : pack (D y) =
      addFour p (read D p) (fun t => ![t.1,t.2.1,t.2.2] y.toAdd) unit := by
    rw [pack, ← terms a v _ (fun i e => by rw [e, zero_mul])]
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
    fin_cases z <;> rfl
  have outs (y : Nine.Three) : (∑ i, D y i * unit (-i)) =
      addFour p (read D p) (fun t => ![t.1,t.2.1,t.2.2] y.toAdd) (fun i => unit (-i)) := by
    rw [← terms a v _ (fun i e => by rw [e, zero_mul])]
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
    fin_cases z <;> rfl
  have eq := converge D (Multiplicative.ofAdd 1)
  simp only [Nine.three_sum, ins, outs] at eq
  exact eq

end ConductorDescent.Interval.Third
