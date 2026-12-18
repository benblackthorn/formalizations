module

public import ConductorDescent.Applications.PentagonOrdering

/-!
# The two images of one parent fiber

Both child maps are injective on a fiber with fixed parent
index. Their images intersect at most at the midpoint. This
accounts for the division by two in the counting formula.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid Binary


variable {s : Stage} {S : Finset ℕ} {i : ℕ}

private theorem common {x : ℕ} (hi : s.index x = i) :
    s.source x = s.parents.getD i 0 := by rw [Stage.source, hi]

private theorem injective (b : s.Basis) (h : ∀ x ∈ S, s.Admits x ∧ s.index x = i)
    (v : Bool) : Set.InjOn (block s v) S := by
  intro x hx y hy he
  obtain ⟨hu, hi⟩ := h _ hx
  obtain ⟨hv, hj⟩ := h _ hy
  have ha := total_number hu
  have hb := total_number hv
  rw [common hi] at ha
  rw [common hj] at hb
  have hh := same_number b he
  have hf : number s false x = number s false y := by cases v <;> omega
  rw [← recover hu, ← recover hv, hi, hj, hf]

private theorem middle (b : s.Basis) (h : ∀ x ∈ S, s.Admits x ∧ s.index x = i) :
    (S.image (block s false) ∩ S.image (block s true)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have half (a) (ha : a ∈ S.image (block s false) ∩ S.image (block s true)) :
      ∃ x ∈ S, block s false x = a ∧
        2*number s false x = piece (s.parents.getD i 0) 0 s.span := by
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp ha
    obtain ⟨x,hx,h₁⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,h₂⟩ := Finset.mem_image.mp hy
    obtain ⟨hu, hi⟩ := h _ hx
    obtain ⟨hv, hj⟩ := h _ hy
    have h₃ := total_number hu
    have h₄ := total_number hv
    rw [common hi] at h₃
    rw [common hj] at h₄
    have he := same_number b (h₁.trans h₂.symm)
    have h₅ := number_le hu
    have h₆ := number_le hv
    exact ⟨x, hx, h₁, by omega⟩
  intro a ha c hc
  obtain ⟨x, hx, h₁, hx'⟩ := half a ha
  obtain ⟨y, hy, h₂, hy'⟩ := half c hc
  obtain ⟨hu, hi⟩ := h _ hx
  obtain ⟨hv, hj⟩ := h _ hy
  have hf : number s false x = number s false y := by omega
  have he : x = y := by rw [← recover hu, ← recover hv, hi, hj, hf]
  rw [← h₁, ← h₂, he]

theorem fiber (b : s.Basis) (h : ∀ x ∈ S, s.Admits x ∧ s.index x = i)
    (hr : Regular s (s.parents.getD i 0)) : S.card ≤ price s (s.parents.getD i 0) := by
  have hs (v : Bool) : S.image (block s v) ⊆ whole s (s.parents.getD i 0) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hu, hi⟩ := h _ hx
    rw [← common hi] at hr ⊢
    exact block_mem hu hr v
  have he := Finset.card_union_add_card_inter (S.image (block s false)) (S.image (block s true))
  rw [Finset.card_image_of_injOn (injective b h false),
    Finset.card_image_of_injOn (injective b h true)] at he
  have ht := middle b h
  have hl := Finset.card_le_card (Finset.union_subset (hs false) (hs true))
  rw [card_whole hr] at hl
  rw [price]
  omega

end ConductorDescent.Pentagon.Count
