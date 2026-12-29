module

public import Cyc22OrbitWeights

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22Orbit_add_self : ∀ p : ZMod 2, p+p = 0 := by decide

theorem c22OrbitLayer_symm {U W : Finset (Fin 22)} {p : ZMod 2}
    (h : W ∈ c22OrbitLayer U p) : U ∈ c22OrbitLayer W p := by
  obtain ⟨g,hg⟩ := (c22OrbitLayer_mem U W p).mp h
  apply (c22OrbitLayer_mem W U p).mpr
  refine ⟨(c22OrbitLeft g).symm (1,0), ?_⟩
  apply c22OrbitMove_injective g p
  rw [c22OrbitMove_comp, Equiv.apply_symm_apply, c22Orbit_add_self, c22OrbitMove_id, hg]

theorem c22OrbitLayer_trans {U V W : Finset (Fin 22)} {p t : ZMod 2}
    (h : V ∈ c22OrbitLayer U p) (k : W ∈ c22OrbitLayer V t) :
    W ∈ c22OrbitLayer U (p+t) := by
  obtain ⟨g, hg⟩ := (c22OrbitLayer_mem U V p).mp h
  obtain ⟨j, hj⟩ := (c22OrbitLayer_mem V W t).mp k
  apply (c22OrbitLayer_mem U W (p+t)).mpr
  exact ⟨c22OrbitLeft j g, by rw [← c22OrbitMove_comp, hg, hj]⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
