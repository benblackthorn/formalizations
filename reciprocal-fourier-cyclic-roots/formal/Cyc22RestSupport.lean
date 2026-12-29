module

public import Cyc22RestPacket

/-! The outer three coefficients are identical; the leading coefficient cannot vanish. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Affine image of a set of seed offsets. -/
@[expose] def copy (y m : F) (S : Keys) : Keys := S.image fun r => y+m*r

theorem into {y m e : F} {S : Keys} (he : e ∈ S) : y+m*e ∈ copy y m S :=
  Finset.mem_image.mpr ⟨e, he, rfl⟩

theorem apart {m : F} (hm : m ≠ 0) (y : F) {r s : F} (hs : r ≠ s) :
    y+m*r ≠ y+m*s := fun e => hs (mul_left_cancel₀ hm (add_left_cancel e))

theorem atom_out {q : C22ProjectiveRoot} {y m k x : F} {S : Keys}
    (hn : x ∉ copy y m S) (r : F) (hr : r ∈ S) (b : ℂ) :
    atom q y m k r b x = 0 := by
  have hx : y+m*r ≠ x := fun h => hn (h ▸ into hr)
  rw [atom, ite_eq_right hx]

theorem packet_within (q : C22ProjectiveRoot) (y m k u : F) :
    Within (copy y m more) (packet q y m k u) := by
  intro x hx
  by_contra hn
  apply hx
  have zero := atom_out (q := q) (k := k) hn
  simp only [packet, Pi.add_apply,
    zero 6 (by simp [more]), zero 3 (by simp [more]), zero 2 (by simp [more]),
    zero 1 (by simp [more, less]), zero 0 (by simp [more, less]),
    zero (-1) (by simp [more, less]), zero_add]

theorem packet_agree (q : C22ProjectiveRoot) (y m k : F) {u x : F}
    (hu : u ≠ 0) (hn : x ∉ copy y m less) :
    packet q y m k u x = packet q y m k (-u) x := by
  obtain ⟨h, g⟩ := same_high q hu
  have zero := atom_out (q := q) (k := k) hn
  simp only [packet, Pi.add_apply, neg_neg, pair_neg, h, g,
    zero 1 (by simp [less]), zero 0 (by simp [less]), zero (-1) (by simp [less])]

theorem packet_live (q : C22ProjectiveRoot) (y k u : F) {m : F} (hm : m ≠ 0) :
    packet q y m k u ≠ 0 := by
  intro he
  have hx := congrFun he (y+m*6)
  have zero (r : F) (hr : r ≠ 6) (b : ℂ) :
      atom q y m k r b (y+m*6) = 0 := by
    rw [atom, ite_eq_right (apart hm y hr)]
  have one : atom q y m k 6 1 (y+m*6) ≠ 0 := by
    rw [atom, ite_eq_left rfl, one_mul]
    exact capWave_ne q _
  simp only [packet, Pi.add_apply, Pi.zero_apply, zero 3 (by decide), zero 2 (by decide),
    zero 1 (by decide), zero 0 (by decide), zero (-1) (by decide), add_zero] at hx
  exact one hx

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
