module

public import Order25LinesStatement
import Order25LinesMoves
import Order25LinesMoments
import Mathlib.Tactic.Ring

/-! Reduce a five-row block to its straight form by centering. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The difference of any two distinct rows runs through all five residues exactly once. -/
@[expose]
def Complete (X : F → F → F) : Prop :=
  ∀ s t : F, s ≠ t → Function.Bijective (fun y => X s y - X t y)

/-- Dephase the exponents of the order-five block at row zero and column zero. -/
def centre (X : F → F → F) (s y : F) : F :=
  X s y - X 0 y - (X s 0 - X 0 0)

theorem centred {X : F → F → F} (hx : Complete X) : Complete (centre X) := by
  intro s t h
  let a := X t 0 - X s 0
  have he : (fun y => centre X s y - centre X t y) =
      (fun y => aff 1 a one_ne_zero (X s y-X t y)) := by
    funext y
    change centre X s y - centre X t y = 1*(X s y-X t y)+a
    simp only [centre,a]
    ring
  rw [he]
  exact (aff 1 a one_ne_zero).bijective.comp (hx s t h)

theorem straight {X : F → F → F} (hx : Complete X)
    (h₀ : ∀ y, X 0 y = 0) (h₁ : ∀ y, X 1 y = y)
    (hz : ∀ s, X s 0 = 0) (s y : F) :
    X s y = X s 1*y := by
  by_cases hs : s=0
  · simp [hs,h₀]
  by_cases ht : s=1
  · simp [ht,h₁]
  have hf : Function.Bijective (X s) := by
    simpa only [h₀,sub_zero] using hx s 0 hs
  have hg : Function.Bijective (fun y => X s y-y) := by
    simpa only [h₁] using hx s 1 ht
  exact multiple (X s) (hz s) hf hg y

/-- A five-block is straight after a column relabelling. Its actual
    row term X s 0 is retained, and only the final column term is free. -/
theorem factor {X : F → F → F} (hx : Complete X) :
    ∃ (π ρ : Equiv.Perm F) (b : F → F),
      ∀ s y, X s (ρ y) = X s 0 + y * π s + b y := by
  have hc := centred hx
  have h₀ (y : F) : centre X 0 y = 0 := by simp [centre]
  have hz (s : F) : centre X s 0 = 0 := by simp [centre]
  have hd : Function.Bijective (centre X 1) := by
    simpa only [h₀,sub_zero] using hc 1 0 one_ne_zero
  let p := Equiv.ofBijective (centre X 1) hd
  have hr : p.symm 0 = 0 := by
    apply p.injective
    rw [p.apply_symm_apply]
    exact (hz 1).symm
  let Y := fun s y => centre X s (p.symm y)
  have hy : Complete Y := fun s t h => (hc s t h).comp p.symm.bijective
  have l (s y : F) : Y s y = Y s 1 * y :=
    straight hy (fun j => h₀ (p.symm j)) (fun j => p.apply_symm_apply j)
      (fun i => by simp [Y,hr,hz]) s y
  have hi : Function.Injective (fun s => Y s 1) := by
    intro s t h
    change Y s 1 = Y t 1 at h
    by_contra hn
    have eq : (Y s 1 - Y t 1) = (Y s 0 - Y t 0) := by
      rw [l s 0,l t 0,h]
      ring
    exact (one_ne_zero : (1 : F) ≠ 0) ((hy s t hn).1 eq)
  let π := Equiv.ofBijective (fun s => Y s 1)
    ⟨hi,(self_iff _).mp hi⟩
  refine ⟨π,p.symm,(fun y => X 0 (p.symm y)-X 0 0),?_⟩
  intro s y
  have h : Y s y = π s*y := l s y
  calc
    _ = Y s y + X 0 (p.symm y) + (X s 0-X 0 0) := by simp only [Y,centre]; ring
    _ = _ := by rw [h]; ring

end LegendrePairs.Order25.Lines
