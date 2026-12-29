module

public import BHT11DirectSectors
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT11DirectSpikeWitness
import BHT11DirectSpikeCharacters
import BHT11DirectBounds

public section

namespace BHT11Direct.SpikeCheck
open BHT11Levels (Axis attainable)
open BHT11Amplify (hadamard gap)
open BHT11Direct.Sectors
open scoped ComplexConjugate

private theorem two_ne {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have e : ((2 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q) := by simpa using h
  have rem : 2 % q = 0 % q := (ZMod.natCast_eq_natCast_iff 2 0 q).mp e
  rw [Nat.mod_eq_of_lt hq, Nat.zero_mod] at rem
  exact (by decide : (2 : ℕ) ≠ 0) rem

theorem ordered {q p : ℕ} [NeZero q] [NeZero p] [Fintype ((ZMod q)ˣ)]
    {ζ η : ℂ} (hq : 2 < q) (hz : IsPrimitiveRoot ζ q) (he : IsPrimitiveRoot η p)
    (ρ : ZMod q →+* ZMod p) (v : Miss q) :
    let M := Fintype.card ((ZMod q)ˣ)
    M * (M-3) ≤ gap (H q p 0 ζ η) ∧
    ∀ r : ℕ,
      let A := H q p r ζ η
      let N := Fintype.card (Axis q p r)
      N = q^2 * p^r ∧ hadamard A ∧ (∀ i j, A i j ^ q = 1) ∧
      IsLeast (attainable A) q ∧
      (∀ i l, (∑ j, A j i * conj (A j l)) = if i = l then (N : ℂ) else 0) ∧
      N^2 ≤ q^4 * gap A ∧ gap A ≤ q^4 * N^2 := by
  have χ := characters hz he
  have h := Ground.bounds χ ρ (Nat.pos_of_ne_zero (NeZero.ne q)) hz
    (by rw [ZMod.natCast_self]) (fun t => ZMod.natCast_zmod_val t) (two_ne hq) v
  refine ⟨h.1, ?_⟩
  intro r
  obtain ⟨size,lo,hi⟩ := h.2 r
  obtain ⟨hm,hp,hl,hc⟩ := witness χ ρ r
  refine ⟨size,hm,hp,hl,hc,?_,?_⟩
  · rw [size]
    exact lo
  · rw [size]
    exact hi

end BHT11Direct.SpikeCheck
