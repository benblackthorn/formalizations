module

public import ConductorDescent.Interval.PrismPrefix
import ConductorDescent.Interval.PrismBucket653
import ConductorDescent.Interval.PrismBucket635
import ConductorDescent.Interval.PrismBucket563
import ConductorDescent.Interval.PrismBucket536
import ConductorDescent.Interval.PrismBucket365
import ConductorDescent.Interval.PrismBucket356

/-!
# Restricting the marked words

Each demand belongs to one of six buckets. Their checks
guarantee that any table satisfying the equations occurs
in the smaller calculation using the proposed marked words.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The possible totals in the first grade on either side. -/
def totals : List Nine.Triple := [(6,5,3),(6,3,5),(5,6,3),(5,3,6),(3,6,5),(3,5,6)]

private theorem checked_demand {t : Nine.Triple} {q : Request} (h : (t,q) ∈ demands) :
    Checked t := by
  have e : (demands.all fun w => decide (w.1 ∈ totals)) = true := by decide +kernel
  have m : t ∈ totals := of_decide_eq_true (List.all_eq_true.mp e _ h)
  simp only [totals,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked653
  · exact checked635
  · exact checked563
  · exact checked536
  · exact checked365
  exact checked356

private theorem restricted {x y w : List Nine.Triple} {allowed : List (List Nine.Triple)}
    (h : (total x,weights (first x) (first y),allowed) ∈ demands)
    (m : w ∈ available x y) : w ∈ allowed := by
  obtain ⟨u,z⟩ := List.mem_filter.mp m
  have t := checked_demand h w u
  have q := List.all_eq_true.mp t _ (List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩)
  simp only [decide_eq_true_eq] at z
  simpa only [z,bne_self_eq_false,Bool.false_or,decide_eq_true_eq] using q

/-- Substitute the proposed lists, keeping the cross equation. -/
@[expose]
def reduced (k : Case) : List Table :=
  let p := odd k.1 k.2
  let l := (proposed k).map Prod.fst
  let r := (proposed k).map Prod.snd
  pairings p l r

theorem reduce {k : Case} {t : Table} (m : k ∈ cases)
    (v : t ∈ matchesFor (odd k.1 k.2)) : t ∈ reduced k := by
  obtain ⟨x,hx,u⟩ := List.mem_flatMap.mp v
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp u
  obtain ⟨w,e⟩ := List.mem_filter.mp hy
  refine List.mem_flatMap.mpr ⟨x,restricted ?_ hx,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨restricted ?_ w,e⟩,rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self ..⟩
  exact List.mem_flatMap.mpr ⟨_,m,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

end ConductorDescent.Interval.Prism
