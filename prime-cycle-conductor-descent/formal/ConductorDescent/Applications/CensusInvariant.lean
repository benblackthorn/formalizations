module

public import ConductorDescent.Applications.CensusRead
public import ConductorDescent.Applications.CensusKeys
import ConductorDescent.Applications.CensusTime

/-!
# A class invariant for the stated equivalence relation

Read the fifth-root digits and apply the common-step invariant.
Each generator preserves its value even when the ambient alphabet
is enlarged. Thus unequal values imply distinct classes.
-/

public section

namespace ConductorDescent.Census

variable {ζ : ℂ} {a : ℕ}

/-- The type of normalized pairs at a specified five-power alphabet. -/
abbrev Normal (a : ℕ) := ↥(normalizedPairs (5 ^ a) (CyclicTime 24))

/-- The generator relation on that type. -/
@[expose]
def Move (P Q : Normal a) : Prop := CyclicMove (5 ^ a) P.val Q.val

theorem move_invariant (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a)
    {P Q : Normal a} (h : Move P Q) :
    classKey (readPair ζ Q.val) = classKey (readPair ζ P.val) := by
  rcases h with ⟨u, v, he⟩ | ⟨σ, he⟩ | ⟨m, hm, he⟩ | he | he | he
  · rw [he]
    exact classKey_translate (readPair ζ P.val) u.toAdd v.toAdd
  · obtain ⟨m, hm, hs⟩ := time_form σ
    rw [he]
    refine Eq.trans ?_ (classKey_dilate (readPair ζ P.val) hm)
    simp only [readPair, Function.comp_apply, hs, dilate]
  · have hk : (m : ZMod 5) ≠ 0 := by
      have hc := (Nat.coprime_pow_right_iff ha _ _).mp hm
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.prime_five.coprime_iff_not_dvd.mp hc.symm
    rw [he]
    refine Eq.trans ?_ (classKey_scale (readPair ζ P.val) hk)
    apply congrArg classKey
    exact Prod.ext
      (funext fun x => read_scaled hζ (P.property.1.1 (Multiplicative.ofAdd x)) hm)
      (funext fun x => read_scaled hζ (P.property.1.2.1 (Multiplicative.ofAdd x)) hm)
  · rw [he]
    exact classKey_swap (readPair ζ P.val)
  · rw [he]
    refine Eq.trans ?_ (classKey_first_adjoint (readPair ζ P.val))
    exact congrArg classKey (Prod.ext (funext fun x => read_star hζ _) rfl)
  rw [he]
  refine Eq.trans ?_ (classKey_second_adjoint (readPair ζ P.val))
  exact congrArg classKey (Prod.ext rfl (funext fun x => read_star hζ _))

theorem invariant (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a)
    {P Q : Normal a} (h : Relation.EqvGen Move P Q) :
    classKey (readPair ζ Q.val) = classKey (readPair ζ P.val) := by
  induction h with
  | rel _ _ h => exact move_invariant hζ ha h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ij.trans ih

end ConductorDescent.Census
