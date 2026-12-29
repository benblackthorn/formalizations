module

public import Cyc22EraseFourPairBlock
public import Cyc22TinyDescent

public section

noncomputable section
namespace Cyc22Tiny11.Orbit.PairGate
open scoped BigOperators Classical
open TwoHits

variable {K : Type} [Field K] {A V : Layers} {p : F → Bool}
variable {Y : Index → K} {s t l m : F}

theorem singular (P : Place K) (mark : Marks V s t l m)
    {c : Bool → F → K} (live : c ≠ 0)
    (off : ∀ b x, ¬ V b x → c b x = 0)
    (rows : ∀ a, adjusted P.z V c (p a) a = 0) :
    value P.z p (s-l) * value P.z p (t-m) =
      value P.z p (t-l) * value P.z p (s-m) := by
  have h := missing_eq P mark off rows l mark.first
  have g := missing_eq P mark off rows m mark.last
  generalize value P.z p (s-l) = a, value P.z p (t-l) = b,
    value P.z p (s-m) = d, value P.z p (t-m) = e at h g ⊢
  by_contra neq
  have n := sub_ne_zero.mpr neq
  apply active P mark live off rows
  · refine (mul_eq_zero.mp (show (a*e-b*d) * c true s = 0 from ?_)).resolve_left n
    calc
      _ = e * (a * c true s + b * c true t) - b * (d * c true s + e * c true t) := by ring
      _ = 0 := by rw [h,g,mul_zero,mul_zero,sub_zero]
  · refine (mul_eq_zero.mp (show (a*e-b*d) * c true t = 0 from ?_)).resolve_left n
    calc
      _ = a * (d * c true s + e * c true t) - d * (a * c true s + b * c true t) := by ring
      _ = 0 := by rw [h,g,mul_zero,mul_zero,sub_zero]

theorem active_mode (P : Place K) (data : Packet V A Y) :
    ∃ j : F, j ≠ 0 ∧ frequency P j Y ≠ 0 := by
  by_contra none
  have all (j : F) : frequency P j Y = 0 := by
    by_cases h : j = 0
    · subst j
      funext b t
      simpa [frequency,transform,entry,P.zero] using data.mean_zero b t
    by_contra bad
    exact none ⟨j,h,bad⟩
  apply data.live
  funext i
  rcases i with ⟨b,t,h⟩
  have zero : transform P.z (fun r => Y (b,t,r)) = 0 := by
    funext j
    exact congrFun (congrFun (all j) b) t
  have inv := P.inverse (fun r => Y (b,t,r)) h
  rw [zero,transform_zero] at inv
  exact inv.symm

/-- One nonzero frequency gives one common Place on all four entries. -/
theorem descend (P : Place K) (data : Packet V A Y)
    (selected : ∀ a, A (p a) a) (mark : Marks V s t l m) :
    ∃ Q : Place K, value Q.z p (s-l) * value Q.z p (t-m) =
      value Q.z p (t-l) * value Q.z p (s-m) := by
  obtain ⟨j,hj,nj⟩ := active_mode P data
  refine ⟨mode P j hj,singular (mode P j hj) mark nj ?_ ?_⟩
  · intro b t ht
    simp [frequency,transform,data.off b t ht]
  · intro a
    rw [← at_row P j hj]
    apply Finset.sum_eq_zero
    intro h _
    rw [data.rows (p a) a (selected a) h,mul_zero]

end Cyc22Tiny11.Orbit.PairGate
end
