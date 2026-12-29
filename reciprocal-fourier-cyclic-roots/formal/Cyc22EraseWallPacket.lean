module

import Cyc22TinyDescent
public import Cyc22EraseWallGate

public section

open scoped BigOperators

/- Use the actual denominator-free shadow, not a lifting of a
   zero modular determinant. No support equality occurs here. -/
noncomputable section
namespace Cyc22Tiny11.Orbit
open scoped Classical

variable {K : Type} [Field K] {V A : Layers} {s l : F}
variable {Y : Index → K} {p : F → Bool}

theorem single_impossible (P : Place K) (split : TwoHits.SplitMask p)
    (selected : ∀ a, A (p a) a)
    (rep : ∀ t, V false t ∧ V true t ↔ t = s)
    (hole : ¬ V false l ∧ ¬ V true l) (data : Packet V A Y) : False := by
  have van (m : F) : frequency P m Y = 0 := by
    by_cases hm : m = 0
    · subst m
      funext b t
      change transform P.z (fun h => Y (b,t,h)) 0 = 0
      simp only [transform,entry,zero_mul,P.zero,one_mul,data.mean_zero]
    · refine single_kernel (mode P m hm) split rep hole ?_ ?_
      · intro b t ht
        simp [frequency,transform,data.off b t ht]
      · intro a
        rw [← at_row P m hm V Y (p a) a]
        simp [data.rows (p a) a (selected a)]
  apply data.live
  funext i
  obtain ⟨b,t,h⟩ := i
  have zero : transform P.z (fun s => Y (b,t,s)) = 0 := by
    funext m
    exact congrFun (congrFun (van m) b) t
  have eq := P.inverse (fun s => Y (b,t,s)) h
  rw [zero] at eq
  change Y (b,t,h) = 0
  simpa [transform] using eq.symm

theorem single_injective (P : Place K) {L : Type} [Field L] (e : ℤ →+* L)
  (inj : Function.Injective e)
    (r : ℤ →+* K) (w : L) (period : w^11 = 1) (live : w ≠ 1)
    (split : TwoHits.SplitMask p)
    (selected : ∀ a, A (p a) a)
    (rep : ∀ t, V false t ∧ V true t ↔ t = s)
    (hole : ¬ V false l ∧ ¬ V true l)
    (x : Bool → F → L) (off : ∀ b t, ¬ V b t → x b t = 0)
    (rows : ∀ b a, A b a → (∑ t : F, piece w x b a t) = 0) : x = 0 := by
  by_contra nx
  obtain ⟨Y,data⟩ := packet e inj r P.two w period live V A x nx off rows
  exact single_impossible P split selected rep hole data

end Cyc22Tiny11.Orbit
end
