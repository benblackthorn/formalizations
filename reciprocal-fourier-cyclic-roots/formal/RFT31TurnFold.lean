module

public import RFT31TurnClasses
public import RFT31GraphDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p g : ℕ} [NeZero p] {R S : Type*} [CommRing R] [CommRing S]

/-- Time indices with the prescribed residue. -/
abbrev lane (n : ℕ) [NeZero n] (s : ZMod p) :=
  (Finset.univ : Finset (ZMod n)).filter (fun j => residue p j = s)

/-- Sum over time positions in one residue class. -/
abbrev column (f : ZMod n → R) (s : ZMod p) := ∑ j ∈ lane n s, f j

theorem sum_column (x : ZMod n → R) :
    (∑ s : ZMod p, column x s) = ∑ j, x j :=
  Finset.sum_fiberwise Finset.univ (residue p) x

theorem fold_wave (x : ZMod n → R) (z : R) (hz : z^p = 1) :
    wave z x = ∑ s : ZMod p, z ^ s.val * column x s := by
  rw [wave,← Finset.sum_fiberwise Finset.univ (residue p)]
  apply Finset.sum_congr rfl
  intro s _
  rw [column, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he := (Finset.mem_filter.mp hj).2
  rw [← he,residue,ZMod.val_natCast,periodic hz]

theorem char_sum_ring (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hn : n = g*p) (s : ZMod p) :
    (∑ k : ZMod p, ((D.z^g)^k.val)^s.val) = if s = 0 then (p : integers K) else 0 := by
  have hz : IsPrimitiveRoot (ω^g) p := IsPrimitiveRoot.pow (NeZero.pos n) hω hn
  apply Subtype.ext
  change (integers K).subtype (∑ k : ZMod p, ((D.z^g)^k.val)^s.val) =
    (integers K).subtype (if s = 0 then (p : integers K) else 0)
  have he : (integers K).subtype D.z = ω := D.hz
  simp only [map_sum,map_pow,he,apply_ite,map_natCast,map_zero]
  simpa only [apply_ite] using character_total hz s

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
