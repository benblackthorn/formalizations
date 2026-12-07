/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.MeterWidth
public import HadamardCount.Listing.Meter.Work
public import HadamardCount.Listing.Program.ListingBasic

/-!
# The meter of the depth-first search

`charge m n D p` is the word instruction charge at a visited prefix `p`. It adds
`15 + |p|` for the stack and cursor to the prefix test charge and the output allowance
`outputWork`. Every visited node pays this allowance. The search writes output only at
accepted leaves. `bitTime` is the meter's charge in bit operations. It adds `setupWork`
to `(W+1)^2` per charged word instruction, where `W = wordBits m n (gramBits G)`.
`storageBits` adds the bits of a finite entry bound to `W+1` bits per word for ten fixed
words and the peak of `stackFrameWords` over the current branch. This charge excludes
the output state.
`polynomial_space` bounds this charge by the bits of the entry bound plus `spacePolynomial`.
If at most `N` prefixes pass at each depth below `m`, `bounded_time_of_width` bounds
the time charge.
-/

public section


namespace HadamardCount.Listing.Instructions

/-- Boolean test deciding whether `prefixTest m n D` evaluates to `1` on `(E, G, p)`. -/
@[expose] def prefixTestPasses {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m)
    (p : List ℕ) : Bool :=
  decide ((prefixTest m n D).eval E G p = 1)

theorem prefixTestPasses_eq {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) :
    prefixTestPasses E n D G = good E n D G := by
  funext p; simp [prefixTestPasses,good,prefixTest_correct]

/-- The word instructions to write an `m × n` output matrix, with the fixed charges of its
two loops, which also cover empty dimensions. The meter charges it at every visited node;
the output function runs only at accepted leaves. -/
@[expose] def outputWork (p m n : ℕ) : ℕ := 4 + m*(4+n*(coordWork p n+4))
/-- Upper bound on the word instructions charged at a visited prefix of length `p`. -/
@[expose] def localWork (p m n : ℕ) : ℕ := 15 + p + nodeWork p m n + outputWork p m n

/-- The word instructions charged at a visited prefix `p`: `15 + |p|` for the stack and the
cursor, every instruction of the prefix test, and the output allowance `outputWork`. -/
@[expose] def charge (m n : ℕ) (D : Alphabet) (p : List ℕ) : ℕ :=
  15+p.length+(prefixTest m n D).ops p.length+outputWork p.length m n

private theorem work_mono {p m n : ℕ} (h : p ≤ m) : localWork p m n ≤ localWork m m n := by
  unfold localWork nodeWork outputWork coordinateChecks pairChecks letterWork dotWork coordWork
  gcongr

theorem charge_le {m n : ℕ} (D : Alphabet) (p : List ℕ) (h : p.length ≤ m) :
    charge m n D p ≤ localWork m m n := by
  apply le_trans _ (work_mono (n := n) h)
  unfold charge localWork
  exact Nat.add_le_add_right (Nat.add_le_add_left (prefixTest_ops _ _ _ _) _) _

/-- The time charge of the setup in bit operations: linear scans of the sizes and of the Gram
matrix and up to `n` multiplications for the radix power, at the width `wordBits m n bG`,
plus `4 (bB + 1)^2` for the comparison with the entry bound. That comparison is the only
operation wider than the width, and its charge is added once, not multiplied by the
search. -/
@[expose] def setupWork (m n bG bB : ℕ) : ℕ :=
  (6*m*m+5*n+4*m+40)*(wordBits m n bG+1)^2 + 4*(bB+1)^2

/-- The search meter's bit-operation charge. It adds the setup charge to `(W+1)^2`
per charged word instruction at width `W = wordBits m n (gramBits G)`. -/
@[expose] def bitTime {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) : ℕ :=
  let E := clippedBound D B G
  let W := wordBits m n (gramBits G)
  setupWork m n (gramBits G) (boundBits B) +
    (W+1)^2 * work ((radix E)^n) (prefixTestPasses E n D G) (charge m n D) m []

/-- The stack frame at a prefix `p`, in words: `12 + m^2 + mn + 2m + |p|`, plus four words for
each word instruction charged at `p`. -/
@[expose] def stackFrameWords (m n : ℕ) (D : Alphabet) (p : List ℕ) : ℕ :=
  12+m*m+m*n+2*m+p.length+4*charge m n D p

/-- Upper bound on the stack frame size `stackFrameWords m n D p` for any prefix of length at
most `m`. -/
@[expose] def stackFrameMax (m n : ℕ) : ℕ := 12+m*m+m*n+3*m+4*localWork m m n

/-- Peak bit space charged by the search meter, combining `boundBits B`, fixed working words,
and peak stack frame words. -/
@[expose] def storageBits {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) : ℕ :=
  let E := clippedBound D B G
  let W := wordBits m n (gramBits G)
  boundBits B + (W+1)*(10+peak ((radix E)^n)
    (prefixTestPasses E n D G) (stackFrameWords m n D) m [])

/-- Polynomial bit-space bound for the search meter excluding `boundBits B`. -/
@[expose] def spacePolynomial (m n bG : ℕ) : ℕ :=
  (wordBits m n bG+1)*(10+(m+1)*stackFrameMax m n)

theorem polynomial_space {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    storageBits n D B G ≤ boundBits B + spacePolynomial m n (gramBits G) := by
  let E := clippedBound D B G
  let ok := prefixTestPasses E n D G
  have hh : peak ((radix E)^n) ok (stackFrameWords m n D) m [] ≤ (m+1)*stackFrameMax m n := by
    refine peak_le_on_tree (m := m) ok _ (stackFrameMax m n) ?_ m [] (by simp) (by simp)
    intro p hp _
    have h := charge_le D p hp (n := n)
    unfold stackFrameWords stackFrameMax
    omega
  unfold storageBits spacePolynomial
  dsimp only
  gcongr

theorem bounded_time_of_width {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (N : ℝ) (hwidth : ∀ j < m, ((prefixes (clippedBound D B G) n D G j).length : ℝ) ≤ N) :
    (bitTime n D B G : ℝ) ≤ setupWork m n (gramBits G) (boundBits B) +
      ((wordBits m n (gramBits G)+1 : ℕ) : ℝ)^2 * (localWork m m n : ℝ) *
        (1+(((radix (clippedBound D B G))^n : ℕ):ℝ)*(m:ℝ)*N) := by
  let E := clippedBound D B G
  let q := (radix E)^n
  let ok := good E n D G
  have hw : work q ok (charge m n D) m [] ≤ localWork m m n * work q ok (fun _ => 1) m [] :=
    work_le_on_tree ok _ _ (fun p h _ => charge_le D p h) m [] (by simp) (by simp)
  have hs : (∑ j ∈ Finset.range m, ((leaves q ok j []).length : ℝ)) ≤ (m:ℝ)*N := by
    apply le_trans (Finset.sum_le_sum fun i hi => hwidth i (Finset.mem_range.mp hi))
    simp
  have hwr : (work q ok (fun _ => 1) m [] : ℝ) ≤ 1+(q:ℝ)*(m:ℝ)*N := by
    rw [work_one]; push_cast
    calc _ ≤ 1+(q:ℝ)*((m:ℝ)*N) := by gcongr
         _ = _ := by ring
  unfold bitTime; dsimp only; rw [prefixTestPasses_eq]
  push_cast
  have hw' : (work q ok (charge m n D) m [] : ℝ) ≤
     (localWork m m n : ℝ) * (work q ok (fun _ => 1) m [] : ℝ) := by exact_mod_cast hw
  rw [mul_assoc]
  gcongr
  simpa only [q,E,Nat.cast_pow] using hw'.trans (mul_le_mul_of_nonneg_left hwr (by positivity))

end HadamardCount.Listing.Instructions
