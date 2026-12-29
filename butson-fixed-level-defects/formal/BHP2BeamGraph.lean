module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic

public section

namespace BHP2Finite

/-- The physical operator is determined by its values on this labelled family. -/
structure Frame (G Ω X : Type*) [Group G] where
  /-- Action of group elements on the space containing the labeled vectors. -/
  act : G → X → X
  /-- Multiplication acts by composition, with the right factor acting first. -/
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  /-- The identity fixes every point of the ambient space. -/
  unit : ∀ x, act 1 x = x
  /-- Vector or point assigned to each permutation label. -/
  beam : Ω → X
  /-- Distinct labels specify distinct points. -/
  injective : Function.Injective beam
  /-- Agreement on all the labeled points determines a group element. -/
  detect : ∀ {g h}, (∀ i, act g (beam i) = act h (beam i)) → g = h

namespace Frame
variable {G Ω X : Type*} [Group G] (F : Frame G Ω X)

/-- The action sends each labeled point to the one prescribed by the permutation. -/
@[expose] def tracks (g : G) (p : Equiv.Perm Ω) : Prop :=
  ∀ i, F.act g (F.beam i) = F.beam (p i)

theorem tracks_one : F.tracks 1 1 := fun i => F.unit (F.beam i)

theorem tracks_mul {g h : G} {p q : Equiv.Perm Ω}
    (a : F.tracks g p) (b : F.tracks h q) : F.tracks (g*h) (p*q) := by
  intro i
  rw [F.mul, b i]
  exact a (q i)

theorem tracks_inv {g : G} {p : Equiv.Perm Ω} (a : F.tracks g p) :
    F.tracks g⁻¹ p⁻¹ := by
  intro i
  have h : F.act g (F.beam (p.symm i)) = F.beam i := by
    rw [a (p.symm i), p.apply_symm_apply]
  change F.act g⁻¹ (F.beam i) = F.beam (p.symm i)
  rw [← h, ← F.mul, inv_mul_cancel, F.unit]

theorem uniq_op {g h : G} {p : Equiv.Perm Ω}
    (a : F.tracks g p) (b : F.tracks h p) : g = h :=
  F.detect fun i => (a i).trans (b i).symm

theorem uniq_perm {g : G} {p q : Equiv.Perm Ω}
    (a : F.tracks g p) (b : F.tracks g q) : p = q :=
  Equiv.ext fun i => F.injective ((a i).symm.trans (b i))

/-- Elements acting on the labeled points through the given permutation subgroup. -/
@[expose] def operators (K : Subgroup (Equiv.Perm Ω)) : Subgroup G where
  carrier := {g | ∃ p : K, F.tracks g p.val}
  one_mem' := ⟨1, F.tracks_one⟩
  mul_mem' := by
    rintro g h ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p*q, F.tracks_mul hp hq⟩
  inv_mem' := by
    rintro g ⟨p, hp⟩
    exact ⟨p⁻¹, F.tracks_inv hp⟩

/-- Permutations realized on the labeled points by the specified group elements. -/
@[expose] def permutations (J : Subgroup G) : Subgroup (Equiv.Perm Ω) where
  carrier := {p | ∃ g : J, F.tracks g.val p}
  one_mem' := ⟨1, F.tracks_one⟩
  mul_mem' := by
    rintro p q ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g*h, F.tracks_mul hg hh⟩
  inv_mem' := by
    rintro p ⟨g, hg⟩
    exact ⟨g⁻¹, F.tracks_inv hg⟩

end Frame
end BHP2Finite
