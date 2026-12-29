module

public import Cyc22EraseLiveThreeMate

public section

/- Read both shared cofactor products at the original cyclic coefficients.
   Doubling the coefficient key avoids any division by two in the notation. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical
open First (Packet dot flat)

/-- Center used in the symmetric pair decomposition of a parity band. -/
@[expose] def center (r : Dyad) (c d i : Axis) : Axis := c+i-(r.1+r.2)*(i+d)
/-- Signed difference between the two dyad entries. -/
@[expose] def gap (r : Dyad) : Axis := r.1-r.2
/-- Symmetric tile with center and offsets determined by the dyad and index. -/
@[expose] def band (r : Dyad) (c d i x : Axis) : ℤ :=
  tile (center r c d i) (c-i) (gap r*(d-i)) x

theorem stretch (l a z v : Axis) (h : 2*(l+a)-z=v) (k : Axis) :
    dot l (k-a) = dot v (2*k-z) := by
  have inj : ∀ x y : Axis, 2*x = 2*y → x = y := by decide
  have e : 2*k-z=v ↔ k-a=l := by
    rw [← h]
    constructor
    · intro eq
      have w := congrArg (fun t : Axis => t+z) eq
      have k' : 2*k = 2*(l+a) := by simpa only [sub_add_cancel] using w
      exact sub_eq_iff_eq_add.mpr (inj _ _ k')
    · intro eq
      rw [sub_eq_iff_eq_add.mp eq]
  simp only [dot,e]

theorem tile_read (r : Dyad) (c d i k : Axis) :
    times (Triple.cross P i c) (Triple.cross (reverse r) i d) k =
      band r c d i (2*k) := by
  let l := -(r.1)*i + -(r.2)*d
  let m := -(r.1)*d + -(r.2)*i
  let z := center r c d i
  let u := c-i
  let v := gap r*(d-i)
  have h₁ : 2*(l+c)-z=u+v := by unfold l z u v center gap; ring
  have h₂ : 2*(m+c)-z=u-v := by unfold m z u v center gap; ring
  have h₃ : 2*(l+i)-z=-(u-v) := by unfold l z u v center gap; ring
  have h₄ : 2*(m+i)-z=-(u+v) := by unfold m z u v center gap; ring
  have e : Triple.cross P i c = dot c - dot i := by
    simp [Triple.cross,P]
  rw [e,times_sub,times_dot,times_dot]
  change (dot l (k-c) - dot m (k-c)) - (dot l (k-i) - dot m (k-i)) =
    twin (u+v) (2*k-z) - twin (u-v) (2*k-z)
  rw [stretch _ _ _ _ h₁,stretch _ _ _ _ h₂,
    stretch _ _ _ _ h₃,stretch _ _ _ _ h₄]
  unfold twin
  ring

theorem reverse_read (r : Dyad) (c d i k : Axis) :
    times (Triple.cross P c i) (Triple.cross (reverse r) d i) k =
      band r c d i (2*k) := by
  rw [← tile_read]
  simp only [Triple.cross,times_sub,times_dot,Pi.sub_apply]
  ring

variable {r : Dyad} {a b c d : Axis} {M : Finset Axis}

theorem paired_trace (r : Dyad) (ne : a ≠ b) (nc : a ≠ c)
    (bc : b ≠ c) (cd : c ≠ d) (k : Axis) :
    trace r (a,b,c) (a,b,d) k = band r c d b (2*k) + band r c d a (2*k) := by
  have eq : Triple.triple (a,b,c) ∩ Triple.triple (a,b,d) = {a,b} := by
    ext x
    by_cases u : x = a
    · simp [Triple.triple,u]
    by_cases v : x = b
    · simp [Triple.triple,v]
    by_cases w : x = c
    · subst x
      simp [Triple.triple,Ne.symm nc,Ne.symm bc,cd]
    simp [Triple.triple,u,v,w]
  have e : a ∉ ({b} : Finset Axis) := by simp [ne]
  rw [trace,gather,eq,Finset.sum_insert e,Finset.sum_singleton]
  simp only [Triple.seed,ite_true,ite_eq_right (Ne.symm ne),tile_read,reverse_read]

theorem binary (h : flat (stroke P r (a,b,c) (a,b,d) M))
    (st : Separate (a,b,c)) (cd : c ≠ d) (x : Axis) :
    band r c d a x % 2 = band r c d b x % 2 := by
  have half : ∀ j : Axis, 2*(6*j)=j := by decide
  have e := even_overlap h (6*x)
  rw [paired_trace r st.1 st.2.1 st.2.2 cd,half] at e
  rw [bitZero, Int.cast_add] at e
  exact (bitEq _ _).mpr ((by decide : ∀ i j : ZMod 2, i + j = 0 → j = i) _ _ e)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
