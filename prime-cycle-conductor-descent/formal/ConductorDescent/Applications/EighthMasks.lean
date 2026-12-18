module

public import ConductorDescent.Applications.EighthLists

/-!
# The twenty masks of weight three

Record the earlier child's three positions in a six-bit
word. Reading the positions against the ordered digit list
recovers the multiplicities of both children.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Binary

/-- The twenty choices, retaining both complementary orientations. -/
@[expose]
def masks := (List.range 64).filter fun m => (List.range 6).countP m.testBit == 3

variable {xs : List Positive.Slot} {m x : ℕ}

theorem chosen (hl : xs.length = 6) (hn : xs.countP Prod.snd = 3) :
    ∃ m ∈ masks, ∀ i < 6, m.testBit i = (xs.getD i (0,false)).2 := by
  let f (i : ℕ) := (xs.getD i (0,false)).2.toNat
  let m := pack 1 f 6
  have hf (i : ℕ) (_ : i < 6) : f i < 2^1 := by
    unfold f
    cases (xs.getD i (0,false)).2 <;> decide
  have hb (i : ℕ) (hi : i < 6) : m.testBit i = (xs.getD i (0,false)).2 := by
    rw [show m = pack 1 f 6 from rfl, Positive.test_pack (by decide) hf (by omega),
      Nat.div_one, Nat.mod_one]
    unfold f
    cases (xs.getD i (0,false)).2 <;> decide
  refine ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt (by decide) hf),?_⟩,hb⟩
  have hh := congrArg (List.countP Prod.snd) (Positive.getD_range hl (0,false))
  rw [List.countP_map, hn] at hh
  apply beq_iff_eq.mpr
  refine Eq.trans (List.countP_congr ?_) hh
  intro i hi
  rw [hb i (List.mem_range.mp hi)]
  rfl

theorem matching (hl : xs.length = 6) (hs : xs.map Prod.fst = labels x)
    (hb : ∀ i < 6, m.testBit i = (xs.getD i (0,false)).2) (b : Bool) (d : Digit 5) :
    (List.range 6).countP (fun i =>
      (labels x).getD i 0 == d.val && m.testBit i == b) =
      xs.countP (fun p => p.1 == d.val && p.2 == b) := by
  have hh := congrArg (List.countP (fun p : Positive.Slot => p.1 == d.val && p.2 == b))
    (Positive.getD_range hl (0,false))
  rw [List.countP_map] at hh
  refine Eq.trans (List.countP_congr ?_) hh
  intro i hi
  have he := List.mem_range.mp hi
  have hi' : i < xs.length := by omega
  rw [hb i he, ← hs]
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.getD_some,
    Function.comp_def]
  rfl

end ConductorDescent.Pentagon.Eighth
