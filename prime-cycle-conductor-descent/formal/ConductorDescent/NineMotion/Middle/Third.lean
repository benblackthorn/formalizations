module

public import ConductorDescent.NineMotion.Middle.Evaluations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# The third mask up to translation

Only the autocorrelation of the smaller mask in the
remaining row is used. Translation drops out. A dilation
just permutes the frequencies. Store both primes together,
using six bits for the first and eight for the second.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Triples OddCatalog Finset Pentagon.Binary

/-- Autocorrelation of the third mask representative at time t. -/
@[expose] def autocount (i t : ℕ) := OddCatalog.small
  (fun k => differenceCount (seed i) (seed i) k) t

/-- Character j of the autocorrelation evaluated modulo p with base w. -/
@[expose] def mode (p w i j : ℕ) :=
  OddCatalog.small (fun b => probe p w b (autocount i) % p) j

/-- Pack the residues modulo 59 and 233 at the dilated frequency. -/
@[expose] def term (i d k : ℕ) :=
  let j := (d*(k+1))%29
  mode 59 3 i j + 2^6 * mode 233 2 i j

/-- Pack fourteen pairs of residues and the mask size for dilation d. -/
@[expose] def record (i d : ℕ) :=
  pack 14 (term i d) 14 + 2^196 * Pairs.count i

/-- Read the mask size above the residue fields. -/
@[expose] def sizeOfMask (u : ℕ) := u >>> 196

/-- Read the six-bit residue modulo 59 in field k. -/
@[expose] def at59 (u k : ℕ) := piece (piece (u%2^196) (k*14) 14) 0 6

/-- Read the eight-bit residue modulo 233 in field k. -/
@[expose] def at233 (u k : ℕ) := piece (piece (u%2^196) (k*14) 14) 6 8

/-- Agreement of the record with the two character sums. -/
structure Represents (u : ℕ) (U : Mask) : Prop where
  card : sizeOfMask u = U.card
  first : ∀ k < 14, (at59 u k : ZMod 59) = value 3 (lag k) (Pairs.alone U)
  second : ∀ k < 14, (at233 u k : ZMod 233) = value 2 (lag k) (Pairs.alone U)

variable {i d k u : ℕ} {a : Site} {U : Mask}

theorem at59_lt (u k : ℕ) : at59 u k < 64 := piece_lt _ _ _

private theorem small_mode (i j : ℕ) :
    mode 59 3 i j < 2^6 ∧ mode 233 2 i j < 2^8 := by
  simp only [mode,OddCatalog.small_eq]
  omega

private theorem short_term (i d k : ℕ) : term i d k < 2^14 := by
  have h := small_mode i ((d*(k+1))%29)
  exact join_lt h.1 h.2

private theorem read_term (i d : ℕ) (hk : k < 14) :
    piece (record i d % 2^196) (k*14) 14 = term i d k := by
  have he : pack 14 (term i d) 14 < 2^196 :=
    pack_lt (by decide) (fun j _ => short_term i d j)
  rw [record,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]
  exact piece_pack (by decide) (fun j _ => short_term i d j) hk

private theorem change (p w i k : ℕ) (ha : a ≠ 0) (b : Site) :
    (mode p w i ((a⁻¹).val*(k+1)%29) : ZMod p) =
    value w (lag k) (Pairs.alone (pull a b (seed i))) := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have he : (↑((a⁻¹).val*(k+1)%29) : Site) = a⁻¹ * lag k := by
    rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,lag]
  have hh (t : ℕ) (_ : t < 29) :
      (autocount i t : ZMod p) = (Pairs.alone (seed i) t : ZMod p) := by
    rw [autocount,OddCatalog.small_eq,Pairs.alone,Int.cast_natCast]
  rw [mode,OddCatalog.small_eq,ZMod.natCast_mod,probe_eq hh,he,value,value]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun t => ?_
  rw [Pairs.alone,pull_lag ha,Pairs.alone,Equiv.mulLeft₀_apply,phase,phase]
  rw [show a⁻¹ * lag k * (a*t) = lag k * t by
    rw [mul_mul_mul_comm,inv_mul_cancel₀ ha,one_mul]]

theorem represents (hi : i < 183) (ha : a ≠ 0) (b : Site) :
    Represents (record i (a⁻¹).val) (pull a b (seed i)) := by
  constructor
  · rw [sizeOfMask,record,pull_card ha,Pairs.size_seed hi]
    exact Pairs.divide (pack_lt (by decide) (fun j _ => short_term i (a⁻¹).val j)) _
  · intro k hk
    rw [at59,read_term _ _ hk,term,first_field (small_mode _ _).1]
    exact change _ _ _ _ ha b
  intro k hk
  rw [at233,read_term _ _ hk,term,second_field (small_mode _ _).1 (small_mode _ _).2]
  exact change _ _ _ _ ha b

end ConductorDescent.NineMotion.Middle.Square
