module

public import Cyc22BandEightConstantWave

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
local notation "keyResidue" => AdjFold.Twelve.residue
namespace ConstantFourier
attribute [local irreducible] ConstantMasks.original ConstantRows.rows

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase sign sign_opp bit opp up parity residue key_read)
open ConstantRows (level)

theorem signed_at {q : C22ProjectiveRoot} {a b o s v : K} {c e : ℂ}
    {A : K → ℂ} {V : Shore} {β j : Fin 2} (α : Fin 2)
    (ha : ∀ t : K, (∑ x : K, A x * phase q (x*t)) = 11 * packet q a b c e t)
    (hs : s = 1 ∨ s = -1) (hl : keys V β = level o s)
    (hn : keys V (opp β) ⊆ level o (-s)) (hv : v ∈ keys V j) :
    (∑ x : K, gauge q o (bit β) A x * (sign α j * phase q (x*v))) +
    (∑ x : K, gauge q o (11 * up s) (dipole a b e) x *
      (sign (opp α) j * phase q (x*v))) = 0 := by
  obtain ⟨nz,h⟩ := matched hs hl hn hv
  rw [move_origin,move_origin,ha,dipole_wave,packet,ite_eq_right nz,zero_sub,sign_opp]
  exact balance h _ _

theorem original_wave (q : C22ProjectiveRoot) {U V : Shore}
    (p : (U,V) ∈ ConstantMasks.original) :
    ∃ (α β : Fin 2) (a b o s : K) (R S : K → ℂ),
      a ≠ b ∧ keys U (opp α) = {a,b} ∧
      (s = 1 ∨ s = -1) ∧ keys V β = level o s ∧
      keys V (opp β) ⊆ level o (-s) ∧ (keys V (opp β)).card = 3 ∧
      (∀ x : K, x ∉ keys U α → R x = 0) ∧
      (∀ x : K, x ∉ keys U (opp α) → S x = 0) ∧ S a ≠ 0 ∧
      ∀ i : ↥V,
        (∑ x : K, R x * (sign α (parity i.val) * phase q (x * keyResidue i.val))) +
        (∑ x : K, S x * (sign (opp α) (parity i.val) * phase q (x * keyResidue i.val))) = 0 := by
  obtain ⟨hu,hv⟩ := ConstantMasks.mem_original.mp p
  obtain ⟨α,a,b,c,e,A,n,hp,_,hz,ha⟩ := supported q hu
  obtain ⟨β,o,s,hs,hl,hn,h3⟩ := ConstantColumns.mem_columns.mp hv
  refine ⟨α,β,a,b,o,s,gauge q o (bit β) A,gauge q o (11 * up s) (dipole a b e),
    n,hp,hs,hl,hn,h3,?_,?_,spike n hs q o e,?_⟩
  · intro x hx
    rw [gauge,hz x hx,mul_zero,zero_mul]
  · intro x hx
    rw [hp] at hx
    exact off_pair hx q o e _
  · intro i
    exact signed_at α ha hs hl hn (key_read i)

end ConstantFourier
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
