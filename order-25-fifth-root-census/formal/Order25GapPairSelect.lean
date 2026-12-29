module

public import Order25GapPairSamples
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- Select interpolation coordinates for the real tangent space. The
   same coordinates will detect both parts of a complex solution. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Sampling

variable {K : Type} [Field K] {S : Submodule K (Mat K)}
variable {J : Finset Cell} {p : Cell}

theorem grow (h : probes S J) {D : Mat K} (hd : D ∈ S)
    (hz : ∀ q ∈ J, read D q = 0) (hn : read D p ≠ 0) :
    probes S (insert p J) := by
  let U := (read D p)⁻¹ • D
  have hu : U ∈ S := S.smul_mem _ hd
  have one : read U p = 1 := inv_mul_cancel₀ hn
  have off (q : Cell) (hq : q ∈ J) : read U q = 0 := by
    change (read D p)⁻¹ * read D q = 0
    rw [hz q hq,mul_zero]
  have away (q : Cell) (hq : q ∈ J) : q ≠ p := by
    intro e
    subst q
    exact hn (hz p hq)
  intro q hq
  rcases Finset.mem_insert.mp hq with eq|old
  · subst q
    refine ⟨U,hu,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with e|hrJ
    · subst r
      rw [ite_eq_left rfl,one]
    · rw [ite_eq_right (away r hrJ),off r hrJ]
  · obtain ⟨Y,hy,hyq⟩ := h q old
    refine ⟨Y - read Y p • U,S.sub_mem hy (S.smul_mem _ hu),?_⟩
    intro r hr
    change read Y r - read Y p * read U r = _
    rcases Finset.mem_insert.mp hr with e|hrJ
    · subst r
      rw [ite_eq_right (Ne.symm (away q old)),one,mul_one,sub_self]
    · rw [off r hrJ,mul_zero,sub_zero,hyq r hrJ]

theorem cover (S : Submodule K (Mat K)) (A : Finset Cell) (n : ℕ) (lim : A.card < n) :
    ∃ J, probes S J ∧
      ∀ X ∈ S, (∀ q ∈ J, read X q = 0) → ∀ p ∈ A, read X p = 0 := by
  induction n generalizing A with
  | zero => exact False.elim (Nat.not_lt_zero _ lim)
  | succ n ih =>
    by_cases has : ∃ p, p ∈ A
    · obtain ⟨p,hp⟩ := has
      have drop : 1 + (A.erase p).card = A.card := by
        simpa using Finset.add_sum_erase A (fun _ => (1:ℕ)) hp
      have less : (A.erase p).card < n := by
        rw [← drop,Nat.add_comm] at lim
        exact Nat.lt_of_succ_lt_succ lim
      obtain ⟨J,hJ,covers⟩ := ih (A.erase p) less
      by_cases more : ∃ D ∈ S, (∀ q ∈ J, read D q = 0) ∧ read D p ≠ 0
      · obtain ⟨D,hd,hz,hn⟩ := more
        refine ⟨insert p J,grow hJ hd hz hn,?_⟩
        intro X hx vanish r hr
        by_cases e : r=p
        · subst r
          exact vanish p (Finset.mem_insert_self _ _)
        · exact covers X hx (fun q hq => vanish q (Finset.mem_insert.mpr (Or.inr hq)))
            r (Finset.mem_erase.mpr ⟨e,hr⟩)
      · refine ⟨J,hJ,?_⟩
        intro X hx vanish r hr
        by_cases e : r=p
        · subst r
          by_contra hn
          exact more ⟨X,hx,vanish,hn⟩
        · exact covers X hx vanish r (Finset.mem_erase.mpr ⟨e,hr⟩)
    · refine ⟨∅,?_,?_⟩
      · intro p hp
        simp at hp
      · intro X _ _ p hp
        exact False.elim (has ⟨p,hp⟩)

theorem coordinates (S : Submodule K (Mat K)) : ∃ J, Exact S J := by
  obtain ⟨J,hJ,covers⟩ :=
    cover S Finset.univ _ (Nat.lt_succ_self (Finset.univ : Finset Cell).card)
  refine ⟨J,⟨?_,hJ⟩⟩
  intro X hx vanish
  apply Matrix.ext
  intro i j
  exact covers X hx vanish (i,j) (Finset.mem_univ _)

end LegendrePairs.Order25.FifthCensus.GapPair.Sampling
end
