module

public import Order25GapPairSamples
public import Order25GapPairVandermonde
import Order25GapPairPivot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- Four differences against bucket 4 on each actual ordered row pair.
   All rows, including the diagonal zeros, stay in the induction. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Sampling

/-- An ordered row pair and a residue to compare with the reference residue four. -/
abbrev Key := (Axis × Axis) × {t : F // t ≠ 4}

variable (K : Type) [Field K]

/-- Sum the velocity differences over the columns in one exponent class. -/
def pile (b : Bool) (i l : Axis) (t : F) : Mat K →ₗ[K] K where
  toFun X := bucket b X i l t
  map_add' X Y := by
    change bucket b (X+Y) i l t = bucket b X i l t + bucket b Y i l t
    unfold bucket
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : digit b i j - digit b l j = t
    · simp only [ite_eq_left h]
      change X i j + Y i j - (X l j + Y l j) = _
      ring
    · simp [h]
  map_smul' c X := by
    change bucket b (c • X) i l t = c * bucket b X i l t
    unfold bucket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : digit b i j - digit b l j = t
    · simp only [ite_eq_left h]
      change c * X i j - c * X l j = c * (X i j - X l j)
      exact (mul_sub _ _ _).symm
    · simp [h]

/-- Subtract the sum for residue four from the selected sum for the same ordered pair. -/
def line (b : Bool) (p : Key) : Mat K →ₗ[K] K :=
  pile K b p.1.1 p.1.2 p.2.val - pile K b p.1.1 p.1.2 4

/-- The velocity subspace cut out by the chosen coefficient differences. -/
def stack (b : Bool) (A : Finset Key) : Submodule K (Mat K) where
  carrier := {X | ∀ p ∈ A, line K b p X = 0}
  zero_mem' := fun p _ => map_zero (line K b p)
  add_mem' := by
    intro X Y hx hy p hp
    rw [map_add,hx p hp,hy p hp,zero_add]
  smul_mem' := by
    intro c X hx p hp
    rw [map_smul,hx p hp,smul_zero]

theorem cut_row (b : Bool) (A : Finset Key) (p : Key) (hp : p ∈ A) (X : Mat K) :
    X ∈ stack K b A ↔ X ∈ stack K b (A.erase p) ∧ line K b p X = 0 := by
  constructor
  · exact fun hx => ⟨fun q hq => hx q (Finset.mem_erase.mp hq).2,hx p hp⟩
  · rintro ⟨hx,hpX⟩ q hq
    by_cases e : q=p
    · exact e.symm ▸ hpX
    · exact hx q (Finset.mem_erase.mpr ⟨e,hq⟩)

theorem empty_stack (b : Bool) : Exact (stack K b ∅) Finset.univ := by
  apply initial
  intro X p hp
  simp at hp

theorem stack_iff (b : Bool) (X : Mat K) :
    X ∈ stack K b Finset.univ ↔ balanced b X := by
  constructor
  · intro hx i l
    change ∀ p ∈ (Finset.univ : Finset Key), line K b p X = 0 at hx
    have all : ∀ p : Key, line K b p X = 0 := by
      simpa only [Finset.mem_univ, true_implies] using hx
    apply (four_zero _).mpr
    intro t
    by_cases e : t=4
    · rw [e]
    · have h := all ((i,l),⟨t,e⟩)
      change bucket b X i l t - bucket b X i l 4 = 0 at h
      exact sub_eq_zero.mp h
  · intro hx p _
    exact sub_eq_zero.mpr ((four_zero _).mp (hx p.1.1 p.1.2) p.2.val)

variable {K}

theorem pile_cast (σ : K →+* ℂ) (b : Bool) (i l : Axis) (t : F) (X : Mat K) :
    bucket b (extend σ X) i l t = σ (bucket b X i l t) := by
  unfold bucket
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : digit b i j - digit b l j = t
  · simp only [ite_eq_left h,map_sub]; rfl
  · simp [h]

theorem line_cast (σ : K →+* ℂ) (b : Bool) (p : Key) (X : Mat K) :
    line ℂ b p (extend σ X) = σ (line K b p X) := by
  change bucket b (extend σ X) p.1.1 p.1.2 p.2.val -
    bucket b (extend σ X) p.1.1 p.1.2 4 =
    σ (bucket b X p.1.1 p.1.2 p.2.val - bucket b X p.1.1 p.1.2 4)
  rw [map_sub,pile_cast,pile_cast]

theorem stack_cast (σ : K →+* ℂ) (b : Bool) (A : Finset Key)
    (X : Mat K) (hx : X ∈ stack K b A) : extend σ X ∈ stack ℂ b A := by
  intro p hp
  rw [line_cast,hx p hp,map_zero]

theorem corresponding (b : Bool) (A : Finset Key) (n : ℕ) (lim : A.card < n) :
    ∃ J, Exact (stack ℚ b A) J ∧ Exact (stack ℂ b A) J := by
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
      obtain ⟨J,ha,hb⟩ := ih (A.erase p) less
      exact shared_step ha hb (stack_cast (Rat.castHom ℂ) b (A.erase p))
        (line ℚ b p) (line ℂ b p) (line_cast (Rat.castHom ℂ) b p)
        (cut_row ℚ b A p hp) (cut_row ℂ b A p hp)
    · have he : A = ∅ := by
        ext p
        simp [show p ∉ A from fun e => has ⟨p,e⟩]
      subst A
      exact ⟨Finset.univ,empty_stack ℚ b,empty_stack ℂ b⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Sampling
end
