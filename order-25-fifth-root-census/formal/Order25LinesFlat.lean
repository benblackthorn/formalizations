module

public import Order25LinesStatement
import Order25LinesMoves
import Order25LinesPull
import Order25LinesCycle
import Mathlib.Tactic.Ring

/-! Identify the flat configurations and the extra translations of the Fourier case. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

variable {B : Chart}

/-- The slot offsets are a common affine row function plus a change of
    base point and a vertical constant, not five disposable row terms. -/
theorem flat_of_extra (h : ¬ Five B) : Flat B := by
  classical
  have hx : ∃ v, Shift B v ∧ ¬ (∃ c : F, ∀ j : Axis, v j = c*j.1) := by
    by_contra hx
    apply h
    intro v hv
    by_contra hn
    exact hx ⟨v,hv,hn⟩
  obtain ⟨v,⟨hv,R,a,ha⟩,hn⟩ := hx
  have hd := all_nonzero ha hv hn
  obtain ⟨l,hl⟩ := common_cycle ha (hd 0)
  let u := fun s : F => (R (s,0)).1
  have step (s : F) : l (u s) = l s + 1 := hl (s,0)
  have off (k s : F) :
      B.D k (u s) = B.D k s + v (k,0) + a (s,0) - (R (s,0)).2*k := by
    calc
      _ = A B (R (s,0)) (k,0) - (R (s,0)).2*k := by simp only [A,u]; ring
      _ = _ := by rw [ha (s,0) (k,0)]; simp only [A]; ring
  let f := fun s => B.D 0 s
  let g := fun s => B.D 1 s - B.D 0 s
  let Z := fun k s => B.D k s - f s - k*g s
  let w := fun k => v (k,0) - v (0,0) - k*(v (1,0)-v (0,0))
  have dz (k s : F) : Z k (u s) = Z k s + w k := by
    simp only [Z,f,g,w,off]
    ring
  refine ⟨l,f,g,delta v,w,(fun k => B.π k (l.symm 0)),
    (fun k => Z k (l.symm 0)),hd,?_,?_⟩
  · intro k s
    exact integrate l u (B.π k) (delta v k) step (fun t => direction_step ha (t,0) k) s
  · intro k s
    calc
      _ = f s + k*g s + Z k s := by simp only [Z]; ring
      _ = _ := by rw [integrate l u (Z k) (w k) step (dz k) s]; ring

theorem extra_fourier : ¬ Five Fourier := by
  intro h
  have hy : Shift Fourier (fun j => j.2) := by
    refine ⟨rfl,liftPerm (aff 1 1 one_ne_zero) (fun _ => Equiv.refl F),
      (fun _ => 0),?_⟩
    intro i j
    change A Fourier (1*i.1+1,i.2) j = A Fourier i j + j.2 + 0
    simp only [A,Fourier,Equiv.refl_apply]
    ring
  obtain ⟨c,hc⟩ := h _ hy
  have eq : (1 : F) = c * 0 := hc (0,1)
  exact one_ne_zero (eq.trans (mul_zero c))

theorem flat_read (hb : Flat B) : Reach Fourier B := by
  obtain ⟨l,f,g,a,b,c,d,ha,hπ,hD⟩ := hb
  refine ⟨l,1,0,f,g,a,b,c,d,one_ne_zero,ha,?_,?_⟩
  · exact fun k s => hπ k s
  · intro k s
    simpa only [Fourier,Equiv.refl_apply,zero_add] using hD k s

theorem extra_iff_fourier : ¬ Five B ↔ Ordinary Fourier B :=
  ⟨fun h => realize (flat_read (flat_of_extra h)),
    fun h hb => extra_fourier (five_forward hb h.back)⟩

theorem flat_iff_fourier : Flat B ↔ Ordinary Fourier B :=
  ⟨fun h => realize (flat_read h),fun h => flat_of_extra (extra_iff_fourier.mpr h)⟩

end LegendrePairs.Order25.Lines
