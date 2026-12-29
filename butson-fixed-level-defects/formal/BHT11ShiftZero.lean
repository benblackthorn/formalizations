module

public import BHT11ShiftFlow

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- For h=0 keep all ℓ values of k.  At each k the input and output
   permutations are the same π k, independently of u and τ. -/
noncomputable section

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter

/-- Complex function on the two prime-field coordinates of an individual clock block. -/
abbrev TileAt (ℓ : ℕ) := (ZMod ℓ) → (ZMod ℓ) → ℂ

/-- Twisted Fourier rectangle operator on the two-coordinate tile. -/
@[expose] def clock (ξ : ℂ) (u : (ZMod ℓ)ˣ) : TileAt ℓ →ₗ[ℂ] (TileAt ℓ) where
  toFun z a x := (ℓ : ℂ)⁻¹ * ∑ b : ZMod ℓ, ∑ y : ZMod ℓ,
    tone ξ (u.val*((a-b)*(y-x))) * z b y
  map_add' z w := by
    funext a x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext a x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro y _
    ring

/-- Common eigenspace of the selected clock twists with phase parameter `τ`. -/
def clockSector (ξ : ℂ) (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) : Submodule ℂ (TileAt ℓ) :=
  common ξ S τ (clock ξ)

theorem mem_clock (ξ : ℂ) (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) (z : TileAt ℓ) :
    z ∈ clockSector ξ S τ ↔ ∀ u ∈ S, clock ξ u z = tone ξ (τ*u.inv) • z :=
  Iff.rfl

/-- Extract the tile at a fixed block after undoing its permutation of row sites. -/
def rowAt (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (z : VAt ℓ) (k : ZMod ℓ) : TileAt ℓ :=
  fun a x => z ((π k).symm a) k x

theorem zero_flow (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (u : (ZMod ℓ)ˣ) (z : VAt ℓ) (s k x : ZMod ℓ) :
    flow ξ π D u 0 z s k x = clock ξ u (rowAt π z k) (π k s) x := by
  have cancel (t y : ZMod ℓ) : skew π D s t k k x y = (π k s - π k t)*(y-x) := by
    unfold skew
    ring
  have reindex := Equiv.sum_comp (π k) (fun b => ∑ y : ZMod ℓ,
    tone ξ (u.val*((π k s-b)*(y-x))) * rowAt π z k b y)
  change (ℓ : ℂ)⁻¹ * (∑ t : ZMod ℓ, ∑ y : ZMod ℓ,
      tone ξ (u.val * skew π D s t k (k + u.inv*0) x y) * z t (k + u.inv*0) y) =
    (ℓ : ℂ)⁻¹ * (∑ b : ZMod ℓ, ∑ y : ZMod ℓ,
      tone ξ (u.val*((π k s-b)*(y-x))) * rowAt π z k b y)
  rw [← reindex]
  simp only [mul_zero, add_zero, cancel, rowAt, Equiv.symm_apply_apply]

theorem zero_iff (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) (z : VAt ℓ) :
    z ∈ sector ξ π D S 0 τ ↔ ∀ k, rowAt π z k ∈ clockSector ξ S τ := by
  rw [mem_sector]
  constructor
  · intro e k
    rw [mem_clock]
    intro u hu
    funext a x
    have v := e u hu ((π k).symm a) k x
    rw [zero_flow, Equiv.apply_symm_apply] at v
    exact v
  · intro e u hu s k x
    have v := (mem_clock ξ S τ _).mp (e k) u hu
    rw [zero_flow, v]
    simp only [Pi.smul_apply, smul_eq_mul, rowAt, Equiv.symm_apply_apply]

/-- Identify the zero-frequency sector with a clock eigenspace for each block. -/
def zeroEquiv (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) :
    sector ξ π D S 0 τ ≃ₗ[ℂ] ((ZMod ℓ) → clockSector ξ S τ) where
  toFun z k := ⟨rowAt π z.val k, (zero_iff ξ π D S τ _).mp z.property k⟩
  invFun f := ⟨fun s k x => (f k).val (π k s) x, by
    apply (zero_iff ξ π D S τ _).mpr
    intro k
    have e : rowAt π (fun s j x => (f j).val (π j s) x) k = (f k).val := by
      funext a x
      simp only [rowAt, Equiv.apply_symm_apply]
    rw [e]
    exact (f k).property⟩
  left_inv z := by
    apply Subtype.ext
    funext s k x
    change z.val ((π k).symm (π k s)) k x = z.val s k x
    rw [Equiv.symm_apply_apply]
  right_inv f := by
    funext k
    apply Subtype.ext
    funext a x
    change (f k).val (π k ((π k).symm a)) x = (f k).val a x
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := by funext k; exact Subtype.ext rfl
  map_smul' _ _ := by funext k; exact Subtype.ext rfl

end Butson.ShiftChart
