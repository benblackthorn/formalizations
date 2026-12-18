module

public import ConductorDescent.Census24.OddRotationBits

/-!
# A sign obstruction on all labels of a palette

Take zero and both signs of each magnitude in the palette.
If a sign assignment is nonconstant on this set and respects
all differences there, no trial uses the palette.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q k : ℕ} {xs ys : Slots q} {p : List ℕ}

/-- All potential labels of rows on the given magnitudes. -/
@[expose]
def envelope (q : ℕ) (p : List ℕ) : List ℕ := 0 :: p.flatMap (fun a => [a,q-a])

/-- An obstruction on every pair of rows having the listed magnitudes. -/
@[expose]
def blocks (q k : ℕ) (p : List ℕ) : Bool :=
  !k.testBit 0 && p.any (fun a => k.testBit a && k.testBit (q-a)) &&
    respectsSet q k (envelope q p)

/-- The binary assignment encoded by the bits of k. -/
@[expose]
def color (k : ℕ) (a : ZMod q) : ZMod 2 := if k.testBit a.val then 1 else 0

variable [NeZero q]

theorem compatible_of_set {as : List ℕ} (h : respectsSet q k as = true)
    (hm : ∀ a ∈ 0::xs, a.val ∈ as) : Compatible xs (color k) := by
  intro a ha b hb
  have he := respects_bit h (a := a) (b := b) (hm _ ha) (hm _ hb)
  simp only [color, he]
  exact (by decide : ∀ i j : Bool,
    (if i ^^ j then 1 else 0 : ZMod 2) =
      (if i then 1 else 0) - (if j then 1 else 0)) _ _

theorem residues {a : ZMod q} (ha : a ≠ 0) :
    a.val = mag a ∨ a.val = q-mag a := by
  have h : NeZero a := ⟨ha⟩
  have ht := ZMod.val_lt a
  rw [mag, ZMod.val_neg_of_ne_zero]
  omega

private theorem inside (h : ∀ a, a ∈ p ↔ a ∈ support (xs ++ ys))
    {x : ZMod q} (hx : x = 0 ∨ x ∈ xs ++ ys) : x.val ∈ envelope q p := by
  by_cases h0 : x = 0
  · simp [h0, envelope]
  have hm := (h _).mpr (mem_support.mpr ⟨(mag_pos h0).ne',x,hx.resolve_left h0,rfl⟩)
  exact List.mem_cons_of_mem 0 (List.mem_flatMap.mpr ⟨_,hm,by simpa using residues h0⟩)

theorem blocked (hq : q.Coprime 5) (hc : Criterion 2) (h : blocks q k p = true) :
    ¬Uses q p := by
  rintro ⟨xs,ys,ht,hp⟩
  simp only [blocks, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨hz,n,hn,h₁,h₂⟩,hs⟩ := h
  obtain ⟨hne,x,hx,rfl⟩ := mem_support.mp ((hp n).mp hn)
  have he := (ht.candidate hq hc).signs (color k)
    (by simp [color, hz])
    (compatible_of_set hs (fun a ha => inside hp ((List.mem_cons.mp ha).imp_right
      (List.mem_append_left _))))
    (compatible_of_set hs (fun a ha => inside hp ((List.mem_cons.mp ha).imp_right
      (List.mem_append_right _)))) x hx
  have h0 : x ≠ 0 := fun e => hne (by simp [e, mag])
  have hh : k.testBit x.val = true := by
    rcases residues h0 with ha|ha
    · rwa [ha]
    rwa [ha]
  simp [color, hh] at he

end ConductorDescent.Census24.OddLabels
