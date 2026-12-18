module

public import ConductorDescent.Statements.TwoConsequences
import ConductorDescent.Boundary.Overlaps

/-!
# Two projected profiles
-/

public section

namespace ConductorDescent

open Boundary Boundary.Projection Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {ℓ r : ℕ}

private theorem profile_count (π : G →* Multiplicative (ZMod ℓ)) (u : Fin r → G) :
    timeCount π (fun x => x ∈ Set.range u) = profile π (cycleSites r u) := by
  funext j
  rw [timeCount, Nat.card_eq_fintype_card, Fintype.card_subtype, profile]
  simp only [mark, sum_boole]
  refine congrArg Finset.card ?_
  ext x
  simp [cycleSites, and_comm, project]

private theorem count_pairs (u : Fin r → G) (t : G) :
    rightCount (fun x => x ∈ Set.range u) t = overlap (cycleSites r u) t := by
  rw [rightCount, Nat.card_eq_fintype_card, Fintype.card_subtype, overlap_eq]
  refine congrArg Finset.card ?_
  ext x
  simp [cycleSites]

private theorem count_products [NeZero ℓ] (π : G →* Multiplicative (ZMod ℓ))
    (u : Fin r → G) (b : ZMod ℓ) :
    projectedOverlap π (fun x => x ∈ Set.range u) b =
      profileCorrelation (timeCount π (fun x => x ∈ Set.range u)) b := by
  rw [profile_count, ← projected_overlap_sum, projectedOverlap]
  simp_rw [count_pairs]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext x
  simp [fibre, project]

private theorem kernel_size (π : G →* Multiplicative (ZMod ℓ)) (onto : Function.Surjective π)
    (b : ZMod ℓ) : (univ.filter fun t => (π t).toAdd = b).card = Nat.card π.ker := by
  have eq : (univ.filter fun t => (π t).toAdd = b) = fibre π b := by
    ext
    simp [fibre, project]
  rw [eq, fibre_equal π onto, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card ?_
  ext x
  simp [fibre, project, MonoidHom.mem_ker]

theorem two_counts :
  ∀ (G : Type u) [Group G] [Fintype G] (ℓ r : ℕ) [NeZero ℓ],
    ℓ.Prime → r.Prime → Odd r → Odd (Fintype.card G) →
    ∀ π : G →* Multiplicative (ZMod ℓ), Function.Surjective π →
      ∀ u v : Fin r → G, Function.Injective u → Function.Injective v →
        let ρ := fun x => (π x).toAdd
        let S := fun x => x ∈ Set.range u
        let T := fun x => x ∈ Set.range v
        let f := timeCount π S
        let g := timeCount π T
        (((∃ c, ∀ j, ρ (u j) + ρ (v j) = c) ∨ (∃ c, ∀ j, ρ (u j) - ρ (v (-j)) = c)) →
          ((∃ c, ∀ j, f j = g (j + c)) ∨ (∃ c, ∀ j, f j = g (c - j))) ∧
          ∀ b : ZMod ℓ, b ≠ 0 →
            projectedOverlap π S b = ∑ j, f j * f (j + b) ∧
            projectedOverlap π S b = projectedOverlap π T b) ∧
        ((∀ t : G, t ≠ 1 → rightCount S t + rightCount T t = r) →
          ∀ b : ZMod ℓ, b ≠ 0 →
            projectedOverlap π S b + projectedOverlap π T b = r * Nat.card π.ker ∧
            Odd (r * Nat.card π.ker)) := by
  intro G gr en ℓ r nl _ _ ro odd π onto u v hu hv ρ S T f g
  have eq (σ : Equiv.Perm (Fin r)) (e : Equiv.Perm (ZMod ℓ))
      (rel : ∀ i, ρ (v (σ i)) = e (ρ (u i))) (a : ZMod ℓ) : f a = g (e a) := by
    unfold f g S T
    rw [profile_count, profile_count]
    exact profile_equiv π hu hv σ e rel a
  constructor
  · intro align
    have matchCounts :
        (∃ c, ∀ j, f j = g (j + c)) ∨ (∃ c, ∀ j, f j = g (c - j)) := by
      rcases align with ⟨c, h⟩ | ⟨c, h⟩
      · refine Or.inr ⟨c, eq (Equiv.refl _) (Equiv.subLeft c) ?_⟩
        intro i
        exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (h i))
      · refine Or.inl ⟨-c, eq (Equiv.neg _) (Equiv.addRight (-c)) ?_⟩
        intro i
        change ρ (v (-i)) = ρ (u i) + -c
        rw [← sub_eq_add_neg, ← h i, sub_sub_cancel]
    refine ⟨matchCounts, fun b _ => ⟨count_products π u b, ?_⟩⟩
    rw [count_products, count_products]
    rcases matchCounts with ⟨c, h⟩ | ⟨c, h⟩
    · exact profileCorrelation_translate f g c b h
    · exact profileCorrelation_reflect f g c b h
  intro pooled b ne
  have size := kernel_size π onto b
  refine ⟨?_, ro.mul (Odd.of_dvd_nat ?_ π.ker.card_subgroup_dvd_card)⟩
  · rw [projectedOverlap, projectedOverlap, ← sum_add_distrib, ← size, Nat.mul_comm r]
    have all (t : G) (ht : t ∈ univ.filter fun a => (π a).toAdd = b) :
        rightCount S t + rightCount T t = r := by
      apply pooled
      rintro rfl
      exact ne ((mem_filter.mp ht).2.symm.trans (project_one π))
    rw [Finset.sum_congr rfl all, sum_const, smul_eq_mul]
  · rwa [Nat.card_eq_fintype_card]

theorem two_counts_statement : TwoCounts.{u} := two_counts

end ConductorDescent
