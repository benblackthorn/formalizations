module

public import ConductorDescent.Statements.NineteenCapacity
public import ConductorDescent.SmallNorm.TraceList
import ConductorDescent.Boundary.Conjugation
import Mathlib.Tactic.Abel

/-!
# Transferring identities between signed sums to normalized traces
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open SmallNorm (traceList traceList_eq)
open Finset

variable {k : ℕ} [NeZero k] {z w u v : ℂ} {A : Row}

/-- A signed sum of letters and the same signed sum of their traces. -/
@[expose]
def Traced (k : ℕ) [NeZero k] (z u : ℂ) : Prop :=
  ∃ X Y, AllLetters k X ∧ AllLetters k Y ∧
    z = X.sum - Y.sum ∧ u = traceList k X - traceList k Y

namespace Traced

omit [NeZero k] in
private theorem plus {X Y : Multiset ℂ} (a : AllLetters k X) (b : AllLetters k Y) :
    AllLetters k (X + Y) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (a x) (b x)

theorem add (a : Traced k z u) (b : Traced k w v) : Traced k (z + w) (u + v) := by
  obtain ⟨X,Y,hx,hy,rfl,rfl⟩ := a
  obtain ⟨U,V,hu,hv,rfl,rfl⟩ := b
  refine ⟨X+U,Y+V,plus hx hu,plus hy hv,?_,?_⟩ <;>
    simp only [traceList,Multiset.map_add,Multiset.sum_add] <;> abel

theorem neg (a : Traced k z u) : Traced k (-z) (-u) := by
  obtain ⟨X,Y,hx,hy,rfl,rfl⟩ := a
  exact ⟨Y,X,hy,hx,neg_sub _ _,neg_sub _ _⟩

theorem mul_sign (a : Traced k z u) (sign : Signed A) :
    Traced k (rowSum A * z) (rowSum A * u) := by
  rcases sign with h | h
  · simpa [h] using (show Traced k (-z) (-u) from a.neg)
  simpa [h] using a

theorem same (a : Traced k z u) (b : Traced k w v) (e : z = w) : u = v := by
  obtain ⟨X,Y,hx,hy,rfl,rfl⟩ := a
  obtain ⟨U,V,hu,hv,rfl,rfl⟩ := b
  rw [sub_eq_sub_iff_add_eq_add] at e ⊢
  have eq := traceList_eq (plus hx hv) (plus hu hy)
    (by rw [Multiset.sum_add,Multiset.sum_add,e])
  simpa only [traceList,Multiset.map_add,Multiset.sum_add] using eq

theorem of_bag {X : Multiset ℂ} (h : AllLetters k X) : Traced k X.sum (traceList k X) :=
  ⟨X,0,h,by simp [AllLetters],by simp,by simp [traceList]⟩

theorem letter (h : z ∈ roots k) : Traced k z (normalizedTrace k z) := by
  have e : AllLetters k {z} := by
    intro x hx
    exact (Multiset.mem_singleton.mp hx).symm ▸ h
  change Traced k z (rootUnitMean k z)
  simpa only [traceList,Multiset.map_singleton,Multiset.sum_singleton] using of_bag e

theorem nat (n : ℕ) : Traced k n n := by
  have e : AllLetters k (Multiset.replicate n 1) := by
    intro x hx
    rw [(Multiset.mem_replicate.mp hx).2]
    exact one_pow k
  simpa [traceList,nsmul_eq_mul,root_unit_mean_one] using of_bag e

theorem sum {ι : Type} (S : Finset ι) (f g : ι → ℂ)
    (h : ∀ i ∈ S, Traced k (f i) (g i)) :
    Traced k (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (nat (k := k) 0)
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih (fun y hy => h y (mem_insert_of_mem hy)))

theorem pair (h : z ∈ roots k) : Traced k (z + star z)
    (normalizedTrace k z + normalizedTrace k (star z)) :=
  (letter h).add (letter (star_letter h))

end Traced

end Order19

end ConductorDescent.Statements
