module

public import ConductorDescent.Interval.Small.Eight.Reading
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Encoding the two binary cuts
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]

/-- Store the eight Boolean values as bits, with site zero least significant. -/
@[expose]
def encode (f : Fin 8 → Bool) : ℕ :=
  (f 0).toNat + (f 1).toNat*2 + (f 2).toNat*4 + (f 3).toNat*8 +
  (f 4).toNat*16 + (f 5).toNat*32 + (f 6).toNat*64 + (f 7).toNat*128

theorem encoded (f : Fin 8 → Bool) :
    encode f < 256 ∧ ∀ i : Fin 8, (encode f).testBit i.val = f i := by
  have all : ∀ a b c d e f g h : Bool,
      let v : Fin 8 → Bool := ![a,b,c,d,e,f,g,h]
      encode v < 256 ∧ ∀ i : Fin 8, (encode v).testBit i.val = v i := by decide +kernel
  have read : ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] = f := by
    funext i
    fin_cases i <;> rfl
  have h := all (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
  dsimp only at h
  rwa [read] at h

theorem read_bit (f : Fin 8 → Bool) (i : Fin 8) : (encode f).testBit i.val = f i :=
  (encoded f).2 i

theorem encoded_mem (f : Fin 8 → Bool) (h0 : f 0 = false) (h : ∑ i, (f i).toNat = 4) :
    encode f ∈ masks := by
  apply List.mem_filter.mpr
  have base : (encode f).testBit 0 = false := (read_bit f 0).trans h0
  exact ⟨List.mem_range.mpr (encoded f).1, by simp [base,expand,read_bit,h]⟩

theorem encoded_split (f g : Fin 8 → Bool) (h : ∑ i, (f i && g i).toNat = 2) :
    split (encode f) (encode g) = true := by
  simp [split,expand,read_bit,h]

end ConductorDescent.Interval.Small.EightSites
