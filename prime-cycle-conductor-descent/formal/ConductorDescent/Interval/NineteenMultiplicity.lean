module

public import ConductorDescent.Interval.NineteenSingleBound
import ConductorDescent.Interval.NineteenShared
import ConductorDescent.SmallNorm.UniqueEdge

/-!
# Counting the directed pairs on the long subgroup

Each isolated label needs two pairs unless its unique pair is
solitary. If any seven-cycle crosses, there are at least thirteen
other labels to fit in the same list of twenty-four pairs.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open Statements.Order19 renaming Edge → Arc, edges → arcs
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

namespace Display

variable (H : Display k A B)

/-- Pairs whose ratio belongs to a specified set. -/
@[expose]
noncomputable def bearing (S : Finset ℂ) : Finset Arc :=
  arcs.filter fun e => H.ratio e ∈ S

theorem cover (sub : S ⊆ H.support) (ne : (1 : ℂ) ∉ S) :
    S ⊆ (H.bearing S).image H.ratio := by
  intro z hz
  have some := (mem_insert.mp (sub hz)).resolve_left (fun eq => ne (eq ▸ hz))
  obtain ⟨e,he,rfl⟩ := mem_image.mp some
  exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he,hz⟩,rfl⟩

theorem separate (dis : Disjoint S T) :
    (H.bearing S).card + (H.bearing T).card ≤ 24 := by
  have no : Disjoint (H.bearing S) (H.bearing T) :=
    disjoint_left.mpr fun _ h g => disjoint_left.mp dis
      (mem_filter.mp h).2 (mem_filter.mp g).2
  rw [← card_union_of_disjoint no, ← arc_count]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

end Display

namespace Major

variable (big : Major H q)
include big

omit big in
private theorem isolated (scarce : (arcs.filter fun e => Solitary H q e).card ≤ 4)
    (clean : ∀ z ∈ S, Clean H.support q z) :
    2 * S.card ≤ (H.bearing S).card + 4 := by
  by_contra! small
  have sub : S ⊆ H.support := fun z hz => (in_ordinary.mp (clean z hz).1).2.1
  have ne : (1 : ℂ) ∉ S := fun hz => (in_ordinary.mp (clean 1 hz).1).1 rfl
  have low := (Nat.add_le_add_left scarce (H.bearing S).card).trans_lt small
  obtain ⟨_,hz,e,he,free,rfl,one⟩ := light_fiber _ _ H.ratio (H.cover sub ne) low
  apply free
  have ok := (mem_filter.mp he).1
  refine mem_filter.mpr ⟨ok,ok,clean _ hz,?_⟩
  intro d hd eq
  exact one d (mem_filter.mpr ⟨hd,eq.symm ▸ hz⟩) eq

theorem crowded (scarce : (arcs.filter fun e => Solitary H q e).card ≤ 4) :
    16 ≤ (H.bearing (ordinary H.support q)).card := by
  let O := ordinary H.support q
  let P := shared H.support q
  have size : O.card = q - 1 := big.labels
  have large := big.large
  by_cases some : P.Nonempty
  · let T := H.support \ axis H.support q ∪ P
    obtain ⟨out,few⟩ := big.crossing some
    have clean (z) (hz : z ∈ O \ P) : Clean H.support q z :=
      ⟨(mem_sdiff.mp hz).1, fun U b hu => (mem_sdiff.mp hz).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,U,b,hu⟩)⟩
    have bound := isolated (H := H) (q := q) scarce clean
    rw [card_sdiff_of_subset (show P ⊆ O from filter_subset _ _)] at bound
    have sub : P ⊆ axis H.support q :=
      fun _ hz => (mem_erase.mp (mem_filter.mp hz).1).2
    have sep : Disjoint (H.support \ axis H.support q) P :=
      disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (sub g)
    have high : 13 ≤ T.card := by
      unfold T
      rw [card_union_of_disjoint sep]
      have := card_pos.mpr some
      omega
    have valid : T ⊆ H.support := union_subset sdiff_subset (sub.trans big.axis_band.1)
    have ne : (1 : ℂ) ∉ T := by
      intro hz
      rcases mem_union.mp hz with a | b
      · exact (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_insert_self _ _,one_pow _⟩)
      exact (mem_erase.mp (mem_filter.mp b).1).1 rfl
    have high' := high.trans ((card_le_card (H.cover valid ne)).trans card_image_le)
    have dis : Disjoint (O \ P) T := by
      apply disjoint_left.mpr
      intro z h g
      rcases mem_union.mp g with m | m
      · exact (mem_sdiff.mp m).2 (mem_erase.mp (mem_sdiff.mp h).1).2
      exact (mem_sdiff.mp h).2 m
    have := H.separate dis
    change P.card ≤ 2 at few
    omega
  have bound := isolated (H := H) (q := q) scarce (S := O) (fun z hz =>
    ⟨hz, fun T b ht => some ⟨z, mem_filter.mpr ⟨hz,T,b,ht⟩⟩⟩)
  change 16 ≤ (H.bearing O).card
  omega

theorem many : 16 ≤ (H.bearing (ordinary H.support q)).card :=
  big.crowded big.solitary

end Major

end ConductorDescent.Interval.Nineteen
