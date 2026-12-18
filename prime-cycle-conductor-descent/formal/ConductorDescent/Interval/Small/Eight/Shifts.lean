module

public import ConductorDescent.Interval.Small.Eight.Bits

/-!
# Recovering the quotient shift from the two bits
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]
variable {n : ℕ} {i j : Fin 8}

namespace Chart

variable (C : Chart G Q) (s : Fin 8 ≃ G) (hn : n < 718) (i j : Fin 8)

omit [Fintype Q] in
theorem vertical :
    within (C.index s hn).x (C.index s hn).y i.val j.val = true ↔
      C.π ((s i)⁻¹ * s j) = C.T.a := by
  rw [within,across,across,x,x,y,y,C.ratio]
  obtain ⟨u,v,h⟩ : ∃ u v, C.tag s i = (u,v) := ⟨_,_,rfl⟩
  rw [h,C.T.up,Equiv.apply_eq_iff_eq]
  generalize C.tag s j = z
  rcases z with ⟨l,r⟩
  cases u <;> cases v <;> cases l <;> cases r <;> decide

omit [Fintype Q] in
theorem horizontal :
    bridge C.T.cyc (C.index s hn).x (C.index s hn).y i.val j.val = true ↔
      C.π ((s i)⁻¹ * s j) = C.T.b := by
  simp only [bridge,across,C.x,C.y,C.ratio]
  obtain ⟨u,v,h⟩ : ∃ u v, C.tag s i = (u,v) := ⟨_,_,rfl⟩
  rw [h,C.T.next,Equiv.apply_eq_iff_eq]
  generalize C.tag s j = z
  rcases z with ⟨l,r⟩
  cases C.T.cyc <;> cases u <;> cases v <;> cases l <;> cases r <;> decide

omit [Fintype Q] in
theorem between :
    across (C.index s hn).x i.val j.val = true ↔
      C.π ((s i)⁻¹ * s j) = C.T.b ∨ C.π ((s i)⁻¹ * s j) = C.T.a * C.T.b := by
  rw [across,x,x,C.ratio,C.ratio,← mul_assoc]
  obtain ⟨u,v,h⟩ : ∃ u v, C.tag s i = (u,v) := ⟨_,_,rfl⟩
  rw [h,C.T.up,C.T.next,C.T.next,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq]
  generalize C.tag s j = z
  rcases z with ⟨l,r⟩
  cases C.T.cyc <;> cases u <;> cases v <;> cases l <;> cases r <;> decide

end Chart

end ConductorDescent.Interval.Small.EightSites
