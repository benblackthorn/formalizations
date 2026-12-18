module

public import ConductorDescent.Applications.TripleRecovery

/-!
# Reading back a ternary partition

For an admissible pair, the recovered vector passes the support
and magnitude tests and its negative signs recover the second part.
This assignment also passes the size test.
-/

public section

namespace ConductorDescent.Triples

open DigitCheck

/-- Duplicate the fixed part for each free sign assignment. -/
@[expose]
def firstPart (a w d i : ℕ) : ℕ := repeatBits w (2 ^ d) (chunk a w i)

/-- A trial yields two masks, the first unchanged and the second from signs. -/
@[expose]
def decoded (a w d q : ℕ) : Part × Part :=
  (read (firstPart a w d) q, read (second a w d) q)

variable {a w d k p o : ℕ} {T : Part}

private theorem signs_ok {s t : Bool} (h : ¬(s = true ∧ t = true))
    {z b n : Bool} (he : value z b n = if s then 0 else if t then -1 else 1) :
    ((z ^^ true ^^ s) || (b && z)) = false ∧ (n && z) = t := by
  decide +revert

private theorem readback (h : Admits (seed (a + p)) T) (hp : p < w) (ho : o < 2 ^ d)
    (hx : ∀ i < 29, coeff w p o (vector a w d i) = signed (seed (a + p)) T i) :
    (bad a w d).testBit (o * w + p) = false ∧
    read (second a w d) (o * w + p) = T := by
  have he (i : ℕ) (hi : i < 29) := by
    have ht : ¬((chunk a w i).testBit p = true ∧
        decide ((i : ZMod 29) ∈ T) = true) := by
      rw [chunk_site a hp hi, decide_eq_true_eq]
      exact fun h' => Finset.disjoint_left.mp h.disjoint h'.1 h'.2
    have hh := hx i hi
    rw [coeff, Lanes.atBit, h.sign] at hh
    exact signs_ok ht (hh.trans (ite_congr (propext (chunk_site a hp hi).symm)
      (fun _ => rfl) (fun _ => ite_congr (propext decide_eq_true_iff.symm)
        (fun _ => rfl) (fun _ => rfl))))
  constructor
  · rw [bad, Bool.eq_false_iff, ne_eq, Plane.anyBit_iff]
    rintro ⟨i, hi, ht⟩
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and,
      repeat_bit hp ho, mask_bit (field_bound hp ho), (he i hi).1] at ht
    exact Bool.false_ne_true ht
  ext x
  rw [mem_read, second, Nat.testBit_and, (he _ x.val_lt).2,
    ZMod.natCast_zmod_val, decide_eq_true_eq]

private theorem fits_bit {C : ℕ → ℕ} {q : ℕ} (hq : q < OddCatalog.width)
    (h : Fits k (read C q).card) :
    (sizes k (OddCatalog.walk 30 C (fun _ => 1) 29)).testBit q = true := by
  have ht (r : ℕ) (hr : r < 30) :=
    (bit_size (C := C) hq hr).mpr
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [sizes, show ¬(4 : ℕ) = 9 by decide, show ¬(4 : ℕ) = 5 by decide,
      ite_false, Nat.testBit_or, Bool.or_eq_true]
    rcases h with h | h | h | h
    · exact .inl (.inl (.inl (ht 5 (by decide) h)))
    · exact .inl (.inl (.inr (ht 10 (by decide) h)))
    · exact .inl (.inr (ht 15 (by decide) h))
    exact .inr (ht 20 (by decide) h)
  · simp only [sizes, show ¬(5 : ℕ) = 9 by decide, ite_false, ite_true,
      Nat.testBit_or, Bool.or_eq_true]
    rcases h with h | h | h | h | h | h
    · exact .inl (.inl (.inl (.inl (.inl (ht 5 (by decide) h)))))
    · exact .inl (.inl (.inl (.inl (.inr (ht 9 (by decide) h)))))
    · exact .inl (.inl (.inl (.inr (ht 10 (by decide) h))))
    · exact .inl (.inl (.inr (ht 14 (by decide) h)))
    · exact .inl (.inr (ht 15 (by decide) h))
    exact .inr (ht 19 (by decide) h)
  exact ht 10 (by decide) h

theorem Admits.kept (h : Admits (seed (a + p)) T) (hp : p < w)
    (hs : passes a w d k = true) :
    ∃ q < OddCatalog.width, (kept a w d k).testBit q = true ∧
      decoded a w d q = (seed (a + p), T) := by
  obtain ⟨hw, hk, hc, _⟩ := prelim hs
  have hb : p < OddCatalog.width :=
    lt_of_lt_of_le hp ((Nat.le_mul_of_pos_right w (Nat.two_pow_pos d)).trans hw)
  have he := mask_bit hp
  rw [← hc, Nat.testBit_and, Bool.and_eq_true, bit_size hb hk, chunk_read a hp] at he
  obtain ⟨o, ho, hexc, hx⟩ := h.recover hp hs
  obtain ⟨hbad, ht⟩ := readback h hp ho hx
  have hq := (field_bound hp ho).trans_le hw
  have hf := h.sizes
  rw [he.1, ← ht] at hf
  refine ⟨_, hq, ?_, ?_⟩
  · rw [Triples.kept, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_or, mask_bit (field_bound hp ho), hexc, hbad, fits_bit hq hf]
    rfl
  refine Prod.ext ?_ ht
  change read (firstPart a w d) (o * w + p) = seed (a + p)
  rw [← chunk_read a hp]
  ext x
  rw [mem_read, mem_read, firstPart, repeat_bit hp ho]

end ConductorDescent.Triples
