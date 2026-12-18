module

public import ConductorDescent.Interval.NineteenLong
import ConductorDescent.SmallNorm.IndexedBlocks
import ConductorDescent.Interval.AssemblyBags

/-!
# Products available to a prescribed cycle

A cycle needs distinct entries, so repeated products can be ignored.
For a nonbase cycle the two corrections cannot contribute.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

/-- Distinct entries with the same power as the phase of the cycle. -/
@[expose]
noncomputable def hits (p : ℕ) (z : ℂ) (X : Multiset ℂ) : Finset ℂ :=
  X.toFinset.filter fun x => x ^ p = z ^ p

theorem hit {a : ℂ} : a ∈ hits p z X ↔ a ∈ X ∧ a ^ p = z ^ p := by
  simp [hits]

theorem needed (hk : k ≠ 0) (pp : p.Prime) (hz : z ∈ roots k) (ne : z ^ p ≠ 1)
    (sub : cycleBag p z ≤ rowBag (correctedList A B t)) :
    p ≤ (hits p z (products t A)).card + (hits p z (products t B)).card := by
  rw [Assembly.corrected] at sub
  have size : (cycleBag p z).toFinset.card = p :=
    (Multiset.toFinset_card_of_nodup (full_block pp (letter_ne_zero hk hz)).1).trans
      (card_cycleBag _ _)
  have included : (cycleBag p z).toFinset ⊆
      hits p z (products t A) ∪ hits p z (products t B) := by
    intro x hx
    have mem := Multiset.mem_toFinset.mp hx
    have same := cycle_power pp mem
    rcases Multiset.mem_add.mp (Multiset.mem_of_le sub mem) with product | one
    · rcases Multiset.mem_add.mp product with l | r
      · exact mem_union.mpr (.inl (hit.mpr ⟨l,same⟩))
      exact mem_union.mpr (.inr (hit.mpr ⟨r,same⟩))
    have : x = 1 := by simpa using one
    exact (ne (same.symm.trans (by rw [this, one_pow]))).elim
  exact size.symm.trans_le ((card_le_card included).trans (card_union_le _ _))

/-- Bound the number of products by recording a finite set of possible
directions for their originating sites. -/
theorem hit_bound {I : Type*} (A : G → ℂ) (t : G) (p : ℕ) (z : ℂ)
    (D : Finset I) (code : G → I)
    (record : ∀ x, (A x * star (A (x * t))) ^ p = z ^ p → code x ∈ D)
    (same : ∀ x y, (A x * star (A (x * t))) ^ p = z ^ p →
      (A y * star (A (y * t))) ^ p = z ^ p → code x = code y →
        A x * star (A (x * t)) = A y * star (A (y * t))) :
    (hits p z (products t A)).card ≤ D.card := by
  let H := hits p z (products t A)
  have source (u : ℂ) (hu : u ∈ H) : ∃ x : G, A x * star (A (x * t)) = u := by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp (hit.mp hu).1
    exact ⟨x,rfl⟩
  choose! g hg using source
  have ok (u) (hu : u ∈ H) : (A (g u) * star (A (g u * t))) ^ p = z ^ p := by
    rw [hg u hu]
    exact (hit.mp hu).2
  apply card_le_card_of_injOn (fun u => code (g u))
  · intro u hu
    exact record _ (ok u hu)
  intro u hu v hv eq
  exact (hg _ hu).symm.trans ((same _ _ (ok u hu) (ok v hv) eq).trans (hg _ hv))

omit [Fintype G] in
theorem crossing_unique {S T : Finset G} {x y : G}
    (hk : k ≠ 0) (row : IsRow k A) (pp : p.Prime) (qp : q.Prime) (sp : s.Prime)
    (diff : q ≠ s) (l : Block A q S) (u : Block A s T)
    (sx : x ∈ S) (tx : x * t ∈ T) (sy : y ∈ S) (ty : y * t ∈ T)
    (eq : (A x * star (A (x * t))) ^ p = (A y * star (A (y * t))) ^ p) : x = y := by
  have nz (i) := letter_ne_zero hk (row i)
  rw [star_eq_inv hk (row _), star_eq_inv hk (row _), ← div_eq_mul_inv,
    ← div_eq_mul_inv] at eq
  exact (power_ratio (nz _) (nz _) (nz _) qp sp diff pp
    (l.2 _ sx _ sy) (u.2 _ tx _ ty) eq).elim (l.1 sx sy)
      (fun e => mul_right_cancel (u.1 tx ty e))

end ConductorDescent.Interval.Nineteen
