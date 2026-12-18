module

public import ConductorDescent.Interval.PrismRestrict
import ConductorDescent.Interval.PrismScores
public import ConductorDescent.Interval.PrismNormal
import ConductorDescent.Interval.PrismChecked

/-!
# Seven possible tables over the quotient of order three

The two traces, the two power tests at the first frequency
and the corresponding cross equation give seven tables.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Boundary Finset Digits

/-- Assemble both rows from a mask pair and its proposed marked words. -/
@[expose]
def assemble (k : Case) : Table :=
  let p := odd k.1 k.2
  let q := (proposed k).headD ([],[])
  ((q.1,p.1),(q.2,p.2))

/-- All tables retained before the last use of the symmetries. -/
@[expose]
def seven : List Table :=
  [assemble (14,77,108),assemble (14,86,90),assemble (14,90,86),
   assemble (14,99,113),assemble (14,108,77),assemble (14,113,99),assemble (15,17,17)]

private theorem found {t : Table} {k : Case} (m : k ∈ cases)
    (v : t ∈ matchesFor (odd k.1 k.2)) : t ∈ seven := by
  have all : (cases.all fun i => (reduced i).all fun s => decide (s ∈ seven)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k m) t (reduce m v))

/-- Both grade words in the fixed order. -/
@[expose]
def read (A : Grid) : Row := (line A 0,line A 1)

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49} {ε : Bool}
  {π : G →* Nine.Three}

private theorem scores_eq (h : Oriented a b equal ε)
    (n : Fintype.card G = 27) (onto : Function.Surjective π) :
    Third.square (triple (table π (grade ∘ a)) 0 1) +
      Third.square (triple (table (view π ε) (grade ∘ b)) 0 1) = 122 := by
  have bin : Third.Binary equal := by unfold Third.Binary Only; decide
  have w := bin.even h n rfl rfl onto
  have eq (π : G →* Nine.Three) (a : G → Fin 49) :
      Third.square (triple (table π (grade ∘ a)) 0 1) =
        Third.profile π (Third.source a) := by
    rw [Third.profile,Nine.three_sum]
    simp only [Third.square,triple,mul_one,sq]
    rfl
  rw [eq,eq,Third.profile_view]
  exact w

theorem seven_tables (h : Oriented a b equal ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    ∃ (x y : G → Fin 49) (e : Bool), Oriented x y equal ε ∧
      (read (table (view π e) x),read (table (view (view π e) ε) y)) ∈ seven := by
  obtain ⟨x,y,e,j,z,l,r⟩ := normalize h n onto
  have q := view_onto onto e
  have d := z.diagram n q
  obtain ⟨p,m,u,v⟩ := listed_masks d (canonical j) l r (scores_eq z n q) (checked j)
  have k : (j,p) ∈ cases := List.mem_flatMap.mpr
    ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨p,m,rfl⟩⟩
  refine ⟨x,y,e,z,found k ?_⟩
  have t := matches_lines d
  rw [u,v] at t
  unfold read
  rw [u,v]
  exact t

end ConductorDescent.Interval.Prism
