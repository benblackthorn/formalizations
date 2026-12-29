module

public import Cyc22EraseWallFrobenius

public section

open scoped BigOperators

/- In the divided-column shadow the sole exceptional column is
   indexed by the actual repeated key s. It is not the missing key l. -/
noncomputable section
namespace Cyc22Tiny11.Orbit
open scoped Classical

variable {K : Type} [Field K] (P : Place K) {V : Layers} {s l : F}
variable {c : Bool → F → K} {p : F → Bool}

/-- Combination of the two layer coefficients retaining the first when present. -/
@[expose] def ordinary := @Cyc22Tiny11.initial

theorem adjusted_single (rep : ∀ t, V false t ∧ V true t ↔ t = s)
    (off : ∀ b t, ¬V b t → c b t = 0) (b : Bool) (a : F) :
    adjusted P.z V c b a = transform P.z (ordinary V c) a +
      (if b then entry P.z a s * c true s else 0) := by
  have single : (∑ t : F, if t = s then
      (if b then entry P.z a t * c true t else 0) else 0) =
      (if b then entry P.z a s * c true s else 0) := by simp
  rw [← single,adjusted,transform,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases m : V false t
  · by_cases n : V true t
    · have eq := (rep t).mp ⟨m,n⟩
      subst t
      cases b <;> simp [ordinary,initial,m]
    · have ne : t ≠ s := fun e => n (((rep t).mpr e).2)
      simp [ordinary,initial,m,ne,off true t n]
  · have ne : t ≠ s := fun e => m (((rep t).mpr e).1)
    simp [ordinary,initial,m,ne,mul_add]

theorem missing_value (rep : ∀ t, V false t ∧ V true t ↔ t = s)
    (hole : ¬ V false l ∧ ¬ V true l)
    (off : ∀ b t, ¬V b t → c b t = 0)
    (rows : ∀ a, adjusted P.z V c (p a) a = 0) :
    (∑ a : F, if p a then power P.z ((s-l)*a) else 0) * c true s = 0 := by
  have inv : transform P.z (transform P.z (ordinary V c)) (-l) +
      (∑ a : F, if p a then power P.z ((s-l)*a) else 0) * c true s = 0 := by
    change (∑ a : F, entry P.z (-l) a * transform P.z (ordinary V c) a) + _ = 0
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    have eq := rows a
    rw [adjusted_single P rep off] at eq
    have z := congrArg (entry P.z (-l) a * ·) eq
    rw [mul_add,mul_zero] at z
    have coeff : entry P.z (-l) a * entry P.z a s = power P.z ((s-l)*a) := by
      rw [entry,entry,← plus P.z P.period]
      congr 1
      ring
    cases h : p a
    · rw [h] at z
      simpa using z
    · rw [h] at z
      simpa [← mul_assoc,coeff] using z
  have hole_zero : ordinary V c l = 0 := by
    simp [ordinary,initial,hole.1,off false l hole.1,off true l hole.2]
  rwa [P.inverse,hole_zero,zero_add] at inv

theorem single_kernel (split : TwoHits.SplitMask p)
    (rep : ∀ t, V false t ∧ V true t ↔ t = s)
    (hole : ¬ V false l ∧ ¬ V true l)
    (off : ∀ b t, ¬V b t → c b t = 0)
    (rows : ∀ a, adjusted P.z V c (p a) a = 0) : c = 0 := by
  have ne : s ≠ l := fun e => hole.1 (((rep l).mpr e.symm).1)
  have free := missing_value P rep hole off rows
  have z := (mul_eq_zero.mp free).resolve_left (gate_nonzero P split (sub_ne_zero.mpr ne))
  have van : transform P.z (ordinary V c) = 0 := by
    funext a
    have e := rows a
    rw [adjusted_single P rep off] at e
    simpa [z] using e
  have zero (t : F) : ordinary V c t = 0 := by
    have e := P.inverse (ordinary V c) t
    rw [van] at e
    simpa [transform] using e.symm
  funext b t
  change c b t = 0
  cases b
  · by_cases h : V false t
    · simpa [ordinary,initial,h] using zero t
    · exact off false t h
  · by_cases h : V false t
    · by_cases k : V true t
      · rwa [(rep t).mp ⟨h,k⟩]
      · exact off true t k
    · simpa [ordinary,initial,h,off false t h] using zero t

end Cyc22Tiny11.Orbit
end
