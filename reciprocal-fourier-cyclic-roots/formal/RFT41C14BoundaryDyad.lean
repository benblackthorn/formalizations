module

public import RFT41C14BoundaryWire

public section

/- Resolve precisely two keys in the original or inverse wave.
   No rank-to-exact-support inference is used. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem sum_dyad (f : K → ℂ) {i j : K} (ne : i ≠ j)
    (support : ∀ t : K, t ≠ i → t ≠ j → f t = 0) :
    (∑ t, f t) = f i + f j := by
  have expand (t : K) : f t = (if t = i then f i else 0) +
      (if t = j then f j else 0) := by
    by_cases a : t = i
    · simp [a,ne]
    by_cases b : t = j
    · simp [b,ne.symm]
    simp [a,b,support t a b]
  calc
    _ = ∑ t : K, ((if t = i then f i else 0) + (if t = j then f j else 0)) :=
      Finset.sum_congr rfl fun t _ => expand t
    _ = _ := by rw [Finset.sum_add_distrib]; simp

variable {M N Y Z : Layer} {w v l s : Slice}

theorem Wire.right_pair (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    {p r : K} (pr : p ≠ r) (miss : Mᶜ = {p,r}) (t : K) :
    7*(l+s) t = ψ q ((-p)*t) * image q (l+s) p +
      ψ q ((-r)*t) * image q (l+s) r := by
  rw [← inverse hq]
  rw [sum_dyad _ pr ?_]
  · rw [show (-t)*p = (-p)*t by ring,show (-t)*r = (-r)*t by ring]
  · intro u up ur
    have hit : u ∈ M := by
      by_contra out
      have z := Finset.mem_compl.mpr out
      rw [miss] at z
      simp [up,ur] at z
    rw [(h.wide u).mp hit,mul_zero]

theorem Wire.left_pair (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    {i j : K} (ne : i ≠ j) (pair : N = {i,j}) (t : K) :
    image q v t = ψ q (i*t)*v i + ψ q (j*t)*v j := by
  rw [image_eq hq]
  apply sum_dyad _ ne
  intro u ui uj
  have z : v u = 0 := by
    by_contra nz
    have e := (h.short u).mp nz
    rw [pair] at e
    simp [ui,uj] at e
  rw [z,mul_zero]

theorem Wire.missing (h : Wire q M N Y Z w v l s) (t : K)
    (ny : t ∉ Y) (nz : t ∉ Z) : l t = 0 ∧ s t = 0 :=
  ⟨Classical.byContradiction fun u => ny ((h.front t).mp u),
   Classical.byContradiction fun u => nz ((h.back t).mp u)⟩

theorem Wire.both (h : Wire q M N Y Z w v l s) (t : K)
    (y : t ∈ Y) (z : t ∈ Z) : image q v t = 0 := by
  have a := (h.plus t).mp y
  rw [sub_eq_zero.mp ((h.minus t).mp z),← two_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by norm_num)

theorem Wire.alone (h : Wire q M N Y Z w v l s) (t : K)
    (key : t ∈ Y ∨ t ∈ Z) (unique : ¬(t ∈ Y ∧ t ∈ Z)) :
    (l+s) t ≠ 0 ∧ image q v t ≠ 0 ∧
      (l-s) t = (stripe Z t:ℂ) * (l+s) t ∧
      image q w t + (stripe Z t:ℂ) * image q v t = 0 := by
  have nz : image q v t ≠ 0 := by
    intro dead
    have eq : t ∈ Y ↔ t ∈ Z := by rw [h.plus,h.minus,dead,add_zero,sub_zero]
    exact unique (key.elim (fun a => ⟨a,eq.mp a⟩) (fun a => ⟨eq.mpr a,a⟩))
  rcases key with y|z
  · have out : t ∉ Z := fun z => unique ⟨y,z⟩
    have eq : s t = 0 := Classical.byContradiction fun u => out ((h.back t).mp u)
    simpa [stripe,out,eq] using
      (show l t ≠ 0 ∧ image q v t ≠ 0 ∧ image q w t + image q v t = 0 from
        ⟨(h.front t).mpr y,nz,(h.plus t).mp y⟩)
  · have out : t ∉ Y := fun y => unique ⟨y,z⟩
    have eq : l t = 0 := Classical.byContradiction fun u => out ((h.front t).mp u)
    simpa [stripe,z,eq,sub_eq_add_neg] using
      (show s t ≠ 0 ∧ image q v t ≠ 0 ∧ image q w t - image q v t = 0 from
        ⟨(h.back t).mpr z,nz,(h.minus t).mp z⟩)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
