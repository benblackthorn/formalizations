module

public import BHP9HexNear

import BHP9HexRoot
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHP9.Hexagon
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {z : ℂ}

/- A common nonzero scalar and up to three consecutive phases can be
forgotten in a zero sum with integral weights. -/
private theorem forget (hz : IsPrimitiveRoot z 12) (u : ℂ) (hu : u ≠ 0)
    (s : I → ℤ) (v : I → ℂ) (zero : ∑ j, v j = 0)
    (read : ∀ j, v j = u*(s j:ℂ) ∨ v j = u*((s j:ℂ)*z) ∨ v j = u*((s j:ℂ)*z^2)) :
    ∑ j, s j = 0 := by
  have parts (j : I) : ∃ a b c : ℤ, s j = a+b+c ∧
      v j = u*((a:ℂ)+(b:ℂ)*z+(c:ℂ)*z^2) := by
    rcases read j with h|h|h
    · exact ⟨s j,0,0,by simp,by simp [h]⟩
    · exact ⟨0,s j,0,by simp,by simp [h]⟩
    · exact ⟨0,0,s j,by simp,by simp [h]⟩
  choose a b c h using parts
  have k : u * (((∑ j, a j : ℤ):ℂ) + ((∑ j, b j : ℤ):ℂ)*z +
      ((∑ j, c j : ℤ):ℂ)*z^2) = 0 := by
    rw [← zero]
    simp only [Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).2.symm
  have g := (mul_eq_zero.mp k).resolve_left hu
  obtain ⟨ha,hb,hc,_⟩ := independent hz (∑ j,a j) (∑ j,b j) (∑ j,c j) 0
    (by simpa only [Int.cast_zero,zero_mul,add_zero] using g)
  calc
    _ = ∑ j, (a j+b j+c j) := Finset.sum_congr rfl fun j _ => (h j).1
    _ = 0 := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ha,hb,hc]; simp

theorem matching (hz : IsPrimitiveRoot z 12) (six : Fintype.card I = 6)
    (r t : I → ℂ) (hr : Near z r) (ht : Near z t)
    (zr : ∑ j, r j = 0) (zt : ∑ j, t j = 0)
    (cross : ∑ j, r j * conj (t j) = 0) : False := by
  obtain ⟨u,hu,a,sa,A⟩ := hr
  obtain ⟨v,hv,b,sb,B⟩ := ht
  have e := forget hz u hu a r zr fun j => Or.elim (A j) Or.inl (fun h => Or.inr (Or.inl h))
  have f := forget hz v hv b t zt fun j => Or.elim (B j) Or.inl (fun h => Or.inr (Or.inl h))
  have nc : conj v ≠ 0 := by
    intro he
    apply hv
    simpa using congrArg (starRingEnd ℂ) he
  have g : ∑ j, a j*b j = 0 := by
    apply forget hz (u*conj v) (mul_ne_zero hu nc) (fun j => a j*b j)
      (fun j => z * (r j * conj (t j)))
    · rw [← Finset.mul_sum,cross,mul_zero]
    intro j
    have q := unit hz
    rcases A j with ha|ha <;> rcases B j with hb|hb <;>
      simp only [ha,hb,map_mul,map_intCast,Int.cast_mul]
    · exact Or.inr (Or.inl (by ring))
    · left
      linear_combination u * conj v * (a j:ℂ) * (b j:ℂ) * q
    · exact Or.inr (Or.inr (by ring))
    · right; left
      linear_combination z * u * conj v * (a j:ℂ) * (b j:ℂ) * q
  have dd : (4:ℤ) ∣ ∑ j, (1+a j)*(1+b j) := by
    apply Finset.dvd_sum
    intro j _
    rcases sa j with h|h <;> rcases sb j with k|k <;> rw [h,k] <;> decide
  have same : ∑ j, (1+a j)*(1+b j) = 6 := by
    simp only [add_mul,mul_add,one_mul,mul_one,Finset.sum_add_distrib]
    simp [e,f,g,six]
  rw [same] at dd
  exact (by decide : ¬ (4:ℤ) ∣ 6) dd

end BHP9.Hexagon
