module

public import Cyc22EraseNarrowDigit
import Cyc22Shared93Phase
public import Cyc22EraseFiveBalance

public section

/- Functoriality of the exact integral expression. No assumption of a field. -/
open Cyc22.Shared93 renaming half → minus

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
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
  have kc (j) : f (a.known i j) = b.known i j := by
    by_cases hv : j ∈ V i <;> simp [known,hv,vc,map_ofNat]
  have lc (k) : f (a.row i k) = b.row i k := by simp [row,uc,m,kc]
  have ac : f (a.front i).det = (b.front i).det := by
    simp [Four.det,Four.volume,Four.small,front,frontCol,m]
  have bc (j) : f (a.B i j) = b.B i j := by
    unfold B
    by_cases h : j = i₀ i
    · simp only [ite_eq_left h]
      simp [Four.adj₀,Four.volume,Four.small,front,frontCol,m,lc]
    simp only [ite_eq_right h]
    by_cases l : j = i₁ i
    · simp only [ite_eq_left l]
      simp [Four.adj₁,Four.volume,Four.small,front,frontCol,m,lc]
    simp only [ite_eq_right l]
    by_cases o : j = i₂ i
    · simp only [ite_eq_left o]
      simp [Four.adj₂,Four.volume,Four.small,front,frontCol,m,lc]
    simp only [ite_eq_right o]
    by_cases u : j = i₃ i
    · simp only [ite_eq_left u]
      simp [Four.adj₃,Four.volume,Four.small,front,frontCol,m,lc]
    simp [u,ac,kc]
  have dc (k) : f (a.diff i k) = b.diff i k := by simp [diff,m,bc]
  have tc (k) : f (a.knownY i k) = b.knownY i k := by
    by_cases hk : k ∈ A i <;> simp [knownY,hk,ac,uc,dc]
  have ec : f (a.rear i).det = (b.rear i).det := by
    simp [Four.det,Four.volume,Four.small,rear,rearCol,m]
  have nc (j) : f (a.tailRow i j) = b.tailRow i j := by simp [tailRow,ac,vc,m,tc,map_ofNat]
  have s₀ : f (a.sum₀ i) = b.sum₀ i := by
    simp [sum₀,Four.adj₀,Four.volume,Four.small,rear,rearCol,m,nc]
  have s₁ : f (a.sum₁ i) = b.sum₁ i := by
    simp [sum₁,Four.adj₁,Four.volume,Four.small,rear,rearCol,m,nc]
  have s₂ : f (a.sum₂ i) = b.sum₂ i := by
    simp [sum₂,Four.adj₂,Four.volume,Four.small,rear,rearCol,m,nc]
  have s₃ : f (a.sum₃ i) = b.sum₃ i := by
    simp [sum₃,Four.adj₃,Four.volume,Four.small,rear,rearCol,m,nc]
  have zc (k) : f (a.Z i k) = b.Z i k := by
    unfold Z
    by_cases ha : k = q₀ i
    · simp only [ite_eq_left ha]
      simp [s₀,ec,dc]
    simp only [ite_eq_right ha]
    by_cases hb : k = other (q₀ i)
    · simp only [ite_eq_left hb]
      simp [s₀,ec,dc]
    simp only [ite_eq_right hb]
    by_cases hc : k = q₁ i
    · simp only [ite_eq_left hc]
      simp [s₁,ec,dc]
    simp only [ite_eq_right hc]
    by_cases hd : k = other (q₁ i)
    · simp only [ite_eq_left hd]
      simp [s₁,ec,dc]
    simp only [ite_eq_right hd]
    by_cases he : k = q₂ i
    · simp only [ite_eq_left he]
      simp [s₂,ec,dc]
    simp only [ite_eq_right he]
    by_cases hf : k = other (q₂ i)
    · simp only [ite_eq_left hf]
      simp [s₂,ec,dc]
    simp only [ite_eq_right hf]
    by_cases hg : k = q₃ i
    · simp only [ite_eq_left hg]
      simp [s₃,ec,dc]
    simp only [ite_eq_right hg]
    by_cases hh : k = other (q₃ i) <;> simp [hh,s₃,ec,dc,tc,map_ofNat]
  simp [test,rc,m,zc,fc,map_ofNat]

end Data

open Polynomial RadialBlock

/-- Polynomial encoding by powers of negative X and the two packet polynomials. -/
@[expose] def encoded (i : Index) : Data ℤ[X] :=
  ⟨fun k j => (-X)^(k.val*j.val), fun k => Narrow.packetPoly (left i k),
    fun j => Narrow.packetPoly (right i j)⟩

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
    exact Narrow.evaluate (q^12) (left i k)
  · intro j
    exact Narrow.evaluate (q^12) (right i j)

/-- Digit encoding using Fourier exponents reduced modulo twenty-two. -/
@[expose] def code (i : Index) : Data Narrow.Digit :=
  ⟨fun k j => (-Narrow.point)^((k.val*j.val)%22),
    fun k => Narrow.digit (left i k),fun j => Narrow.digit (right i j)⟩

theorem at_digit (i : Index) :
    aeval Narrow.point ((encoded i).test i) = (code i).test i := by
  apply Data.natural i (aeval Narrow.point : ℤ[X] →ₐ[ℤ] Narrow.Digit).toRingHom (encoded i) (code i)
  · intro k j
    change aeval Narrow.point ((-X : ℤ[X])^(k.val*j.val)) = (-Narrow.point)^((k.val*j.val)%22)
    rw [map_pow,map_neg,aeval_X]
    let n := k.val*j.val
    change (-Narrow.point)^n = (-Narrow.point)^(n%22)
    calc
      _ = (-Narrow.point)^((n%22)+22*(n/22)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (-Narrow.point)^22 = 1 by decide +kernel,one_pow,mul_one]
  · intro k
    exact Narrow.evaluate Narrow.point (left i k)
  · intro j
    exact Narrow.evaluate Narrow.point (right i j)

/-- Nonvanishing of the indexed digit test. -/
@[expose] def Paid (i : Index) : Prop := (code i).test i ≠ 0

theorem certify (i : Index) (marks : ∀ k, At i k) (ok : Paid i)
    (q : ℂ) (hq : IsPrimitiveRoot q 22) : Radial q (A i) (V i) := by
  apply of_nonzero i q hq marks
  intro zero
  apply ok
  rw [← at_digit i]
  apply Narrow.forward hq
  rw [at_complex i q hq,zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
