module

public import Order25FifthCensusStatement
import Order25LinesSymmetric
import Order25UnionCode
import Order25UnionTransport

/-! Relate symmetry of a class to symmetry of its representatives. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Solution

open scoped Classical

open LegendrePairs.Order25.Lines (PhysicalOrd RowArm)
open LegendrePairs.Order25.Lines.Orbit (Deck tag tag_eq)
open Order25.RowIncidence.Physical (arm_iff ordinary_flip UnionDeck code_eq)

theorem symmetric_iff (H : Square) (h : eligible H) :
    ordinary (turn H) H ↔
      ∃ K : Square, eligible K ∧ ordinary H K ∧ ∀ i j, K i j = K j i := by
  constructor
  · intro t
    have move : PhysicalOrd (turn H) H := t
    have r : RowArm H := by
      rcases h.2 with hr|hc
      · exact hr
      · exact (arm_iff move).mp hc
    let a : Deck := ⟨H,h.1,r⟩
    have hf : LegendrePairs.Order25.Lines.Orbit.Compare.FixedBoth (tag a) := ⟨a,rfl,move⟩
    obtain ⟨b,e,s⟩ := (LegendrePairs.Order25.Lines.Orbit.Compare.physical_symmetry (tag a)).mp hf
    exact ⟨b.val,⟨b.property.1,Or.inl b.property.2⟩,(tag_eq a b).mp e.symm,s⟩
  · rintro ⟨K,k,t,s⟩
    let a : UnionDeck := ⟨H,h⟩
    let b : UnionDeck := ⟨K,k⟩
    have move : PhysicalOrd H K := t
    have e : PhysicalOrd (turn H) (turn K) := ordinary_flip move
    have et : turn K = K := funext fun i => funext fun j => s j i
    rw [et] at e
    have p := (code_eq (_root_.Order25.RowIncidence.Physical.turn a) b).mpr e
    have q := (code_eq a b).mpr move
    exact (code_eq (_root_.Order25.RowIncidence.Physical.turn a) a).mp (p.trans q.symm)

end LegendrePairs.Order25.FifthCensus.Solution
