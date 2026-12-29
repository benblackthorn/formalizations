module

import Cyc22Shared93Phase
public import Cyc22EraseNarrowBalance

public section

/- Functoriality of the exact integral expression. No assumption of a field. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis
open Cyc22.Shared93 renaming half → minus

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

namespace Data
variable {R S : Type} [CommRing R] [CommRing S]

theorem natural (i : Index) (f : R →+* S) (a : Data R) (b : Data S)
    (m : ∀ k j, f (a.m k j) = b.m k j)
    (x : ∀ k, f (a.x k) = b.x k) (y : ∀ j, f (a.y j) = b.y j) :
    f (a.test i) = b.test i := by
  have Xc (k) : f (a.X k) = b.X k := by simp [X,m,x]
  have Yc (k) : f (a.Y k) = b.Y k := by simp [Y,m,y]
  have uc (k) : f (a.u i k) = b.u i k := by simp [u,x,Xc]
  have vc (j) : f (a.v i j) = b.v i j := by simp [v,x,Xc]
  have rc (j) : f (a.r i j) = b.r i j := by simp [r,y,Yc]
  have fc (k) : f (a.f i k) = b.f i k := by simp [Data.f,y,Yc]
  have oc (j) : f (a.other i j) = b.other i j := by
    by_cases hv : j ∈ V i <;> simp [other,hv,vc,map_ofNat]
  have ac : f (a.free i) = b.free i := by simp [free,uc,oc]
  have bc (j) : f (a.b i j) = b.b i j := by
    by_cases hj : j = 11 <;> simp [Data.b,hj,oc,ac]
  have dc (k) : f (a.delta i k) = b.delta i k := by simp [delta,m,bc]
  have tc (k) : f (a.T i k) = b.T i k := by
    by_cases hk : k ∈ A i <;> simp [T,hk,uc,dc]
  have ec : f (a.E i) = b.E i := m _ _
  have nc : f (a.N i) = b.N i := by simp [N,vc,m,tc,map_ofNat]
  have zc (k) : f (a.Z i k) = b.Z i k := by
    unfold Z
    split_ifs <;> simp [nc,ec,dc,tc,map_ofNat]
  simp [test,rc,m,zc,fc,map_ofNat]

end Data

open Polynomial RadialBlock

/-- Polynomial with the packet entries as coefficients in residue order. -/
@[expose] def packetPoly (p : Packet) : ℤ[X] := ∑ a : Axis, (p a : ℤ[X]) * X^a.val

/-- Narrow data encoded by packet polynomials and powers of negative X. -/
@[expose] def encoded (i : Index) : Data ℤ[X] :=
  ⟨fun k j => (-X)^(k.val*j.val), fun k => packetPoly (left i k),
    fun j => packetPoly (right i j)⟩

theorem evaluate {R : Type} [CommRing R] [Algebra ℤ R] (z : R) (p : Packet) :
    aeval z (packetPoly p) = ∑ t : Axis, (p t : R) * z^t.val := by
  simp [packetPoly]

theorem at_complex (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    aeval (q^12) ((encoded i).test i) = (complex i q).test i := by
  apply Data.natural i (aeval (q^12) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom (encoded i) (complex i q)
  · intro k j
    have hq' : -(q^12) = q := by
      rw [show 12 = 11+1 from rfl,pow_succ,minus hq]
      ring
    change aeval (q^12) ((-X : ℤ[X])^(k.val*j.val)) = coeff q k j
    rw [original_entry]
    change aeval (q^12) ((-X : ℤ[X])^(k.val*j.val)) = q^(k.val*j.val)
    rw [map_pow,map_neg,aeval_X,hq']
  · intro k
    exact evaluate (q^12) (left i k)
  · intro j
    exact evaluate (q^12) (right i j)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
