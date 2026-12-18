module

public import ConductorDescent.Interval.Small.Eight.Chart
public import ConductorDescent.Interval.Small.Eight.Masks

/-!
# The two half-cuts of a translated row
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]
variable {n : ℕ} {i j : Fin 8}

namespace Chart

variable (C : Chart G Q) (s : Fin 8 ≃ G)

omit [Fintype Q] in
theorem first : encode (fun i => (C.tag s i).1) ∈ masks := by
  apply encoded_mem _ (by simp only [zero])
  have h (u : Bool × Bool) : u.1.toNat =
      (if u = (true,false) then 1 else 0) + (if u = (true,true) then 1 else 0) := by
    rcases u with ⟨x,y⟩
    cases x <;> cases y <;> decide
  simp only [h,sum_add_distrib,C.twice]

omit [Fintype Q] in
theorem second : encode (fun i => (C.tag s i).2) ∈ masks := by
  apply encoded_mem _ (by simp only [zero])
  have h (u : Bool × Bool) : u.2.toNat =
      (if u = (false,true) then 1 else 0) + (if u = (true,true) then 1 else 0) := by
    rcases u with ⟨x,y⟩
    cases x <;> cases y <;> decide
  simp only [h,sum_add_distrib,C.twice]

omit [Fintype Q] in
theorem both :
    split (encode (fun i => (C.tag s i).1)) (encode (fun i => (C.tag s i).2)) = true := by
  apply encoded_split
  have h (u : Bool × Bool) : (u.1 && u.2).toNat = if u = (true,true) then 1 else 0 := by
    rcases u with ⟨x,y⟩
    cases x <;> cases y <;> decide
  simp only [h,C.twice]

/-- Combine list n with the two quotient masks determined by this ordering of the sites. -/
@[expose]
noncomputable def index (hn : n < 718) : Index :=
  ⟨n,_,_,hn,C.first s,C.second s,C.both s⟩

omit [Fintype Q] in
theorem x (hn : n < 718) (i : Fin 8) :
    (C.index s hn).x.testBit i.val = (C.tag s i).1 :=
  read_bit (fun j => (C.tag s j).1) i

omit [Fintype Q] in
theorem y (hn : n < 718) (i : Fin 8) :
    (C.index s hn).y.testBit i.val = (C.tag s i).2 :=
  read_bit (fun j => (C.tag s j).2) i

end Chart

end ConductorDescent.Interval.Small.EightSites
