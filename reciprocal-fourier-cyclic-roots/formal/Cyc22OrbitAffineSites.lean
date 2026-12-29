module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Order

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- The 110 affine motions of one residue word. A parity switch is a
separate argument: it must not be included in the stabilizer at a tie. -/
abbrev C22OrbitMotion := (ZMod 11)ˣ × ZMod 11

/-- Residue coordinate of an orbit site modulo eleven. -/
@[expose] def c22OrbitResidue (i : Fin 22) : ZMod 11 := i.val
/-- Parity coordinate of an orbit site. -/
@[expose] def c22OrbitParity (i : Fin 22) : ZMod 2 := i.val

/-- Original site in 0,…,21 with the two prescribed CRT coordinates. -/
@[expose] def c22OrbitSite (r : ZMod 11) (p : ZMod 2) : Fin 22 :=
  ⟨if r.val % 2 = p.val then r.val else r.val + 11, by
    have hr := ZMod.val_lt r
    split <;> omega⟩

theorem c22OrbitSite_coord :
    ∀ r : ZMod 11, ∀ p : ZMod 2,
      c22OrbitResidue (c22OrbitSite r p) = r ∧ c22OrbitParity (c22OrbitSite r p) = p := by
  decide

theorem c22OrbitSite_readback :
    ∀ i : Fin 22, c22OrbitSite (c22OrbitResidue i) (c22OrbitParity i) = i := by
  decide

theorem c22OrbitSite_ext {i j : Fin 22}
    (hr : c22OrbitResidue i = c22OrbitResidue j)
    (hp : c22OrbitParity i = c22OrbitParity j) : i = j := by
  calc
    _ = c22OrbitSite (c22OrbitResidue i) (c22OrbitParity i) := (c22OrbitSite_readback i).symm
    _ = _ := by rw [hr, hp, c22OrbitSite_readback]

/-- Odd site lifting the multiplicative component of an orbit motion. -/
@[expose] def c22OrbitSlope (g : C22OrbitMotion) : Fin 22 := c22OrbitSite g.1 1
/-- Site lifting the translation component with the selected parity. -/
@[expose] def c22OrbitShift (g : C22OrbitMotion) (p : ZMod 2) : Fin 22 := c22OrbitSite g.2 p

theorem c22OrbitMotion_ne_zero (g : C22OrbitMotion) : (g.1 : ZMod 11) ≠ 0 := by
  let : Fact (1 < (11 : ℕ)) := ⟨by decide⟩
  exact g.1.ne_zero

theorem c22OrbitSlope_unit (g : C22OrbitMotion) :
    Nat.Coprime (c22OrbitSlope g).val 22 := by
  have h : ∀ r : ZMod 11, r ≠ 0 → Nat.Coprime (c22OrbitSite r 1).val 22 := by decide
  exact h g.1 (c22OrbitMotion_ne_zero g)

/-- Affine permutation formula on sites modulo twenty-two. -/
@[expose] def c22OrbitMoveSite (g : C22OrbitMotion) (p : ZMod 2) (i : Fin 22) : Fin 22 :=
  ⟨((c22OrbitSlope g).val * i.val + (c22OrbitShift g p).val) % 22,
    Nat.mod_lt _ (by decide)⟩

private theorem c22Orbit_cast_mod {R : Type} [Semiring R] (h : (22 : R) = 0) (n : ℕ) :
    ((n % 22 : ℕ) : R) = (n : R) := by
  have he := congrArg (fun k : ℕ => (k : R)) (Nat.mod_add_div n 22)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h, zero_mul, add_zero] using he

/-- The same affine permutation acts on both parity words. -/
theorem c22OrbitMoveSite_residue (g : C22OrbitMotion) (p : ZMod 2) (i : Fin 22) :
    c22OrbitResidue (c22OrbitMoveSite g p i) = (g.1 : ZMod 11) * c22OrbitResidue i + g.2 := by
  change ((((c22OrbitSlope g).val * i.val + (c22OrbitShift g p).val) % 22 : ℕ) :
    ZMod 11) = _
  rw [c22Orbit_cast_mod (by decide : (22 : ZMod 11) = 0), Nat.cast_add, Nat.cast_mul]
  change c22OrbitResidue (c22OrbitSite g.1 1) * c22OrbitResidue i +
    c22OrbitResidue (c22OrbitSite g.2 p) = _
  rw [(c22OrbitSite_coord g.1 1).1, (c22OrbitSite_coord g.2 p).1]

theorem c22OrbitMoveSite_parity (g : C22OrbitMotion) (p : ZMod 2) (i : Fin 22) :
    c22OrbitParity (c22OrbitMoveSite g p i) = c22OrbitParity i + p := by
  change ((((c22OrbitSlope g).val * i.val + (c22OrbitShift g p).val) % 22 : ℕ) :
    ZMod 2) = _
  rw [c22Orbit_cast_mod (by decide : (22 : ZMod 2) = 0), Nat.cast_add, Nat.cast_mul]
  change c22OrbitParity (c22OrbitSite g.1 1) * c22OrbitParity i +
    c22OrbitParity (c22OrbitSite g.2 p) = _
  rw [(c22OrbitSite_coord g.1 1).2, (c22OrbitSite_coord g.2 p).2, one_mul]

/-- Injective site map for the chosen affine motion and parity. -/
@[expose] def c22OrbitEmbed (g : C22OrbitMotion) (p : ZMod 2) : Fin 22 ↪ Fin 22 where
  toFun := c22OrbitMoveSite g p
  inj' := by
    intro i j he
    apply c22OrbitSite_ext
    · have h := congrArg c22OrbitResidue he
      rw [c22OrbitMoveSite_residue, c22OrbitMoveSite_residue] at h
      have hm := congrArg (fun t : ZMod 11 => (↑(g.1⁻¹) : ZMod 11) * t) (add_right_cancel h)
      simpa only [Units.inv_mul_cancel_left] using hm
    · have h := congrArg c22OrbitParity he
      rw [c22OrbitMoveSite_parity, c22OrbitMoveSite_parity] at h
      exact add_right_cancel h

/-- Image of a site mask under the affine orbit embedding. -/
@[expose] def c22OrbitMove (g : C22OrbitMotion) (p : ZMod 2)
    (U : Finset (Fin 22)) : Finset (Fin 22) :=
  U.map (c22OrbitEmbed g p)

theorem c22OrbitMove_card (g : C22OrbitMotion) (p : ZMod 2) (U : Finset (Fin 22)) :
    (c22OrbitMove g p U).card = U.card :=
  Finset.card_map _

theorem c22OrbitMove_injective (g : C22OrbitMotion) (p : ZMod 2) :
    Function.Injective (c22OrbitMove g p) :=
  Finset.map_injective (c22OrbitEmbed g p)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
