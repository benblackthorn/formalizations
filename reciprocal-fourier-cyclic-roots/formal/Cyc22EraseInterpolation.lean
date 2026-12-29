module

public import Cyc22EraseOpen
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/- Interpolation needs no reducedness, no simple-point test, no
   exhaustiveness, and no numerical length. It gives the quotient
   onto the open algebra and the listed residue fields. -/
namespace Cyc22.LengthInterface.Erasure.Scheme
open scoped BigOperators Classical
noncomputable section

variable {S C : Type} [CommRing S] [Algebra ℂ S] [CommRing C] [Algebra ℂ C]
variable {ι : Type} {r : S →ₐ[ℂ] C} {g : S} {p : ι → S →ₐ[ℂ] ℂ}

/-- Simultaneous restriction to the critical algebra and evaluations at the marked points. -/
@[expose] def readAll (r : S →ₐ[ℂ] C) (p : ι → S →ₐ[ℂ] ℂ) :
    S →ₐ[ℂ] C × (ι → ℂ) :=
  r.prod (AlgHom.pi (A := fun _ : ι => ℂ) p)

theorem read_eq {x y : S} :
    readAll r p x = readAll r p y ↔ r x = r y ∧ ∀ i, p i x = p i y :=
  ⟨fun e => ⟨congrArg Prod.fst e,fun i => congrFun (congrArg Prod.snd e) i⟩,
   fun e => Prod.ext e.1 (funext e.2)⟩

theorem read_zero {x : S} :
    readAll r p x = 0 ↔ r x = 0 ∧ ∀ i, p i x = 0 :=
  ⟨fun e => ⟨congrArg Prod.fst e,fun i => congrFun (congrArg Prod.snd e) i⟩,
   fun e => Prod.ext e.1 (funext e.2)⟩

theorem pair_polynomial (sep : Function.Injective p) (i j : ι) :
    ∃ t : S, p i t = 1 ∧ (j ≠ i → p j t = 0) := by
  by_cases e : j = i
  · exact ⟨1,map_one _,fun h => False.elim (h e)⟩
  have different : ∃ a : S, p i a ≠ p j a := by
    by_contra no
    apply e
    apply sep
    apply AlgHom.ext
    intro a
    exact Eq.symm (Classical.byContradiction fun ne => no ⟨a,ne⟩)
  obtain ⟨a,ha⟩ := different
  let b := a - algebraMap ℂ S (p j a)
  have hi : p i b ≠ 0 := by
    dsimp only [b]
    rw [map_sub,(p i).commutes]
    exact sub_ne_zero.mpr ha
  have hj : p j b = 0 := by
    dsimp only [b]
    rw [map_sub,(p j).commutes]
    exact sub_self _
  refine ⟨(p i b)⁻¹ • b,?_,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hi]
  · intro _
    rw [map_smul,hj,smul_zero]

variable [Fintype ι]

theorem point_supported (onto : Function.Surjective r) (unit : ∃ d : C, d * r g = 1)
    (sep : Function.Injective p) (closed : ∀ i, p i g = 0) (i : ι) :
    ∃ e : S, r e = 0 ∧ ∀ j, p j e = if j = i then 1 else 0 := by
  obtain ⟨d,hd⟩ := unit
  obtain ⟨b,hb⟩ := onto d
  let f : ι → S := fun j => Classical.choose (pair_polynomial sep i j)
  have good (j : ι) : p i (f j) = 1 ∧ (j ≠ i → p j (f j) = 0) :=
    Classical.choose_spec (pair_polynomial sep i j)
  refine ⟨(1 - b*g) * ∏ j, f j,?_,?_⟩
  · rw [map_mul,map_sub,map_one,map_mul,hb,hd,sub_self,zero_mul]
  · intro j
    rw [map_mul,map_sub,map_one,map_mul,closed j,mul_zero,sub_zero,one_mul,map_prod]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one (fun k _ => (good k).1)
    · rw [ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ j) ((good j).2 e)

theorem fill (onto : Function.Surjective r) (unit : ∃ d : C, d * r g = 1)
    (sep : Function.Injective p) (closed : ∀ i, p i g = 0) (c : C) (v : ι → ℂ) :
    ∃ x : S, r x = c ∧ ∀ i, p i x = v i := by
  obtain ⟨a,ha⟩ := onto c
  let f : ι → ℂ := fun i => v i - p i a
  let e : ι → S := fun i => Classical.choose (point_supported onto unit sep closed i)
  have good (i : ι) : r (e i) = 0 ∧ ∀ j, p j (e i) = if j = i then 1 else 0 :=
    Classical.choose_spec (point_supported onto unit sep closed i)
  refine ⟨a + ∑ i, f i • e i,?_,?_⟩
  · have z : (∑ i, r (f i • e i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,(good i).1,smul_zero]
    rw [map_add,ha,map_sum,z,add_zero]
  · intro j
    have entry (i : ι) : p j (f i • e i) = if j = i then f i else 0 := by
      rw [map_smul,(good i).2 j,smul_eq_mul,mul_ite,mul_one,mul_zero]
    have s : (∑ i, p j (f i • e i)) = f j := by simp [entry]
    rw [map_add,map_sum,s]
    exact (add_comm _ _).trans (sub_add_cancel _ _)

theorem onto_all [Module.Finite ℂ S] (loc : Principal r g)
    (sep : Function.Injective p) (closed : ∀ i, p i g = 0) :
    Function.Surjective (readAll r p) := by
  rintro ⟨c,v⟩
  obtain ⟨x,hx,hv⟩ := fill loc.onto loc.unit sep closed c v
  exact ⟨x,Prod.ext hx (funext hv)⟩

/-- Algebra equivalence obtained from the bijective joint restriction map. -/
@[expose] def schemeEquiv [Module.Finite ℂ S] (loc : Principal r g)
    (sep : Function.Injective p) (closed : ∀ i, p i g = 0)
    (joint : Function.Injective (readAll r p)) : S ≃ₐ[ℂ] C × (ι → ℂ) :=
  AlgEquiv.ofBijective (readAll r p) ⟨joint,onto_all loc sep closed⟩

end
end Cyc22.LengthInterface.Erasure.Scheme
