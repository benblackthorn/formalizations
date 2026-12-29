module

public import Cyc22EraseLiveQuad
public import Cyc22EraseLiveShapes

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {M : Finset Key} {s t : Key → Key}

/-- First-coordinate weighted power difference over the chosen set. -/
@[expose] def slope (M : Finset Key) (j : ℕ) := ∑ x ∈ M, x * (x^j-1)
/-- Square-weighted power difference over the chosen set. -/
@[expose] def curve (M : Finset Key) (j : ℕ) := ∑ x ∈ M, x^2 * (x^j-1)

theorem shape_minor (m : Other M) :
    0 ∉ M ∧ M.card = 4 ∧ 1 ∉ M ∧ slope M 1 ≠ 0 ∧
      slope M 1 * curve M 2 - slope M 2 * curve M 1 ≠ 0 := by
  rcases m with rfl|rfl|rfl|rfl|rfl <;> decide

theorem at_selected (shape : Other M) (lo : Low 4 t)
    (h : Contact (insert 1 M) (insert 0 M)ᶜ (fun x => s x+t x) (fun x => s x-t x)) :
    mu t 7 ≠ 0 := by
  obtain ⟨z,_,_,run,nz⟩ := shape_minor shape
  have equal (x : Key) (hx : x ∈ insert 0 M) : s x = t x :=
    sub_eq_zero.mp (h.minus x (fun bad => (Finset.mem_compl.mp bad) hx))
  have plus := h.plus 0 (by simp [z]; decide)
  have bound : t 0 = 0 := by
    change s 0 + t 0 = 0 at plus
    rw [equal 0 (by simp),← two_mul] at plus
    exact cancel 2 _ (by decide) plus
  intro drop
  obtain ⟨a,b,formula⟩ := low_square lo drop bound
  have zero (j : ℕ) (lt : j < 4) : a * curve M j + b * slope M j = 0 := by
    apply cancel 2 _ (by decide)
    calc
      _ = ∑ x ∈ M, (s x + t x)*(x^j-1) := by
        rw [curve,slope,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [equal x (Finset.mem_insert_of_mem hx),formula]
        ring
      _ = ∑ x : Key, (s x + t x)*(x^j-1) := by
        refine Finset.sum_subset (Finset.subset_univ M) ?_
        intro x _ off
        by_cases e : x = 1
        · rw [e,one_pow,sub_self,mul_zero]
        have dead := h.plus x (by simp [e,off])
        change s x+t x = 0 at dead
        rw [dead,zero_mul]
      _ = mu (fun x => s x+t x) j - mu (fun x => s x+t x) 0 := by
        simp only [mu,pow_zero,mul_sub,mul_one,Finset.sum_sub_distrib]
      _ = 0 := by rw [h.base j lt,h.base 0 (by decide),sub_self]
  have p := zero 1 (by decide)
  have q := zero 2 (by decide)
  have az : a = 0 := by
    apply cancel _ _ nz
    calc
      _ = slope M 1 * (a*curve M 2+b*slope M 2) -
          slope M 2 * (a*curve M 1+b*slope M 1) := by ring
      _ = 0 := by rw [p,q,mul_zero,mul_zero,sub_zero]
  have bz : b = 0 := by
    rw [az,zero_mul,zero_add,mul_comm] at p
    exact cancel _ _ run p
  have tz (x : Key) : t x = 0 := by rw [formula,az,bz,zero_mul,zero_mul,add_zero]
  have sz : ∀ x, s x = 0 := by
    apply zero_moments 1 {1} s (by decide)
    · intro x off
      by_cases inside : x ∈ M
      · exact (equal x (Finset.mem_insert_of_mem inside)).trans (tz x)
      · have ne := mt Finset.mem_singleton.mpr off
        have killed := h.plus x (by simp [ne,inside])
        change s x + t x = 0 at killed
        rwa [tz,add_zero] at killed
    · intro j lt
      simpa only [tz,add_zero] using h.base j (lt.trans (by decide : (1:ℕ) < 4))
  obtain ⟨x,hit⟩ := h.some
  simp [sz,tz] at hit

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
