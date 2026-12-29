module

public import Order25SpectrumClosing
import Order25LinesExtract
import Order25GapPairOrdinaryAngular

public section

/- A second trajectory is prescribed at the first two ordered row labels. Their
   relative coordinate is forced to be a fixed-point-free shift. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General

variable {P : Rays} {T : PhaseTable}

theorem trajectory (e : routed P T ^ 5 = 1) (x y : F) (diff : y ≠ x) :
    ∃ s : Equiv.Perm F, Midpoints P unitStep s ∧ s 0=x ∧ s 1=y := by
  have n : P 0 y - P 0 x ≠ 0 := sub_ne_zero.mpr (fun h => diff ((P 0).injective h))
  obtain ⟨s,hs,zero,dir⟩ := every_start e (x,⟨_,n⟩)
  refine ⟨s,hs,zero,(P 0).injective ?_⟩
  change s 0=x at zero
  change P 0 (s 1)-P 0 (s 0)=P 0 y-P 0 x at dir
  rw [zero] at dir
  exact ((sub_add_cancel (P 0 (s 1)) (P 0 x)).symm.trans
    ((congrArg (fun a : F => a + P 0 x) dir).trans (sub_add_cancel _ _)))

theorem plain_only (e : routed P T ^ 5 = 1) : Uniform P := by
  obtain ⟨s,hs,_,_⟩ := trajectory e 0 1 (by decide)
  obtain ⟨t,ht,zero,one⟩ := trajectory e (s 1) (s 2)
    (fun eq => (by decide : (2 : F) ≠ 1) (s.injective eq))
  let g := fun i => s.symm (t i)
  have injection : Function.Injective g := s.symm.injective.comp t.injective
  let f := fun i x => P (i*unitStep.val) (s x)
  have first (i : F) : Plain (f i) ∨ Bent (f i) i :=
    pin_mid ((P (i*unitStep.val)).injective.comp s.injective) (hs i)
  have other (i : F) : Mid (fun x => f i (g x)) i := by
    simpa only [f,g,Mid,Equiv.apply_symm_apply] using
      (show Mid (fun x => P (i*unitStep.val) (t x)) i from ht i)
  have tilted (i : F) (c : Bent (f i) i) : Mid (fun x => (g x-i)^3) i := by
    obtain ⟨a,b,n,e⟩ := c
    exact (under_affine (f := fun x => f i (g x)) (g := fun x => (g x-i)^3)
      (b := b) n (fun x => e (g x)) i).mp (other i)
  have ok : compatible g := by
    intro i
    rcases first i with ⟨a,b,n,e⟩|c
    · exact Or.inl ((under_affine (f := fun x => f i (g x)) (g := g)
        (b := b) n (fun x => e (g x)) i).mp (other i))
    · exact Or.inr (tilted i c)
  have line := second_line injection ok
  have nfix (k : F) : g k ≠ k := by
    obtain ⟨a,b,_,law⟩ := line
    have eq₀ : a*0+b=1 := (law 0).symm.trans (by simp only [g,zero,Equiv.symm_apply_apply])
    have eq₁ : a*1+b=2 := (law 1).symm.trans (by simp only [g,one,Equiv.symm_apply_apply])
    rw [law]
    exact (show ∀ a b k : F, a*0+b=1 → a*1+b=2 → a*k+b ≠ k by decide)
      _ _ _ eq₀ eq₁
  refine ⟨s,?_⟩
  intro k
  have u := (first k).resolve_right (fun c => nfix k (fixes_key line k (tilted k c)))
  simpa only [f,unitStep,mul_one] using u

theorem ordinary_plain {A : EMatrix} (hb : physicalB A) (hr : physicalR A)
    (spec : (angular phase A 1).charpoly = fourier) :
    ∃ D : PhaseTable, Compare A (letter basic D) := by
  obtain ⟨B,d⟩ := LegendrePairs.Order25.Lines.extract (H := entries phase A) hb hr
  have m := decode_read (A := A) (B := B) d
  have q := (compare_angular m 1).symm.trans spec
  obtain ⟨D,u⟩ := plain_order (byRow B) (plain_only (fifth_on_grid q))
  exact ⟨D,compare_join m u⟩

/-- Swap the row-cycle and fibre coordinates of the phase offset. -/
def swapTable (D : PhaseTable) : PhaseTable := fun p => D (p.2,p.1)

theorem plain_flip (D : PhaseTable) :
    transposed (letter basic D) = letter basic (swapTable D) := by
  funext i j
  change j.2*i.1 + D (j.1,i.1) + i.2*j.1 = i.2*j.1 + D (j.1,i.1) + j.2*i.1
  ring

theorem whole_plain {A : EMatrix} (hb : physicalB A)
    (arm : physicalR A ∨ physicalR (transposed A))
    (spec : (angular phase A 1).charpoly = fourier) :
    ∃ D : PhaseTable, Compare A (letter basic D) := by
  rcases arm with hr|hc
  · exact ordinary_plain hb hr spec
  obtain ⟨D,d⟩ := ordinary_plain (transpose_B hb) hc ((flip_angular A 1).symm.trans spec)
  exact ⟨swapTable D,by rw [← plain_flip]; exact compare_flip d⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
