module

public import Cyc22SquareTideCenteredHead

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- A mask together with a nonzero dilation. The latter witnesses a strictly
smaller orbit representative unless this mask is in the displayed list. -/
@[expose] def certifies (r : ℕ) (x : Finset Key × Dial) : Prop :=
  x.1.card = r ∧ center x.1 = 0 ∧
    (digitCode (travel (dialAt x.2) x.1) < digitCode x.1 ∨ x.1 ∈ letters r)

/-- Distinct centered masks have disjoint translation orbits of length eleven. -/
private theorem translation_bound {r : ℕ} (lo : 0 < r) (hi : r ≤ 5)
    (U : Finset (Finset Key)) (hu : ∀ A ∈ U, A.card = r ∧ center A = 0) :
    U.card * 11 ≤ Nat.choose 11 r := by
  let v : Finset Key × Key → Finset Key := fun x => travel (slide x.2) x.1
  have hk : (Finset.univ : Finset Key).card = 11 := by decide
  have sub : (U ×ˢ (Finset.univ : Finset Key)).image v ⊆ bunch r := by
    intro B b
    obtain ⟨⟨A,i⟩,ha,rfl⟩ := Finset.mem_image.mp b
    exact in_bunch ((moved_card _ _).trans (hu A (Finset.mem_product.mp ha).1).1)
  have inj : Set.InjOn v (↑(U ×ˢ (Finset.univ : Finset Key))) := by
    rintro ⟨A,i⟩ a ⟨B,j⟩ b e
    obtain ⟨ca,za⟩ := hu A (Finset.mem_product.mp a).1
    obtain ⟨cb,zb⟩ := hu B (Finset.mem_product.mp b).1
    change travel (slide i) A = travel (slide j) B at e
    have c := congrArg center e
    rw [center_shift,center_shift,za,zb,ca,cb,zero_add,zero_add] at c
    have f : i = j := mul_left_cancel₀ (cast_nonzero lo hi) c
    subst j
    exact Prod.ext (travel_cancel _ e) rfl
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_product,bunch,
    Finset.card_powersetCard,hk] at size
  exact size

private theorem cover_table {r : ℕ} (lo : 0 < r) (hi : r ≤ 5)
    (L : List (Finset Key × Dial)) (size : L.length * 11 = Nat.choose 11 r)
    (nd : (L.map (fun x => digitCode x.1)).Nodup)
    (ok : ∀ x ∈ L, certifies r x) : Heads r := by
  let U := (L.map Prod.fst).toFinset
  have hd : (L.map Prod.fst).Nodup := by
    apply List.Nodup.of_map digitCode
    rw [List.map_map]
    exact nd
  have card : U.card = L.length :=
    (List.toFinset_card_of_nodup hd).trans (List.length_map _)
  intro Y b c first
  have present : Y ∈ U := by
    by_contra absent
    have bound := translation_bound lo hi (insert Y U) (by
      intro A h
      rcases Finset.mem_insert.mp h with eq | mem
      · subst A
        exact ⟨(Finset.mem_powersetCard.mp b).2,c⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact ⟨(ok a ha).1,(ok a ha).2.1⟩)
    rw [Finset.card_insert_of_notMem absent,card,←size] at bound
    omega
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
  exact (ok x hx).2.2.resolve_left (not_lt_of_ge (first x.2))

private def table2 : List (Finset Key × Dial) :=
  [({5,6},⟨1,by decide⟩),
   ({4,7},⟨4,by decide⟩),
   ({3,8},⟨2,by decide⟩),
   ({2,9},⟨3,by decide⟩),
   ({1,10},⟨5,by decide⟩)]

private theorem distinct2 : (table2.map (fun x => digitCode x.1)).Nodup := by
  decide +kernel

private theorem valid2 : ∀ x ∈ table2, certifies 2 x := by
  simp only [table2, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem letters_two : Heads 2 :=
  cover_table (by decide) (by decide) table2 (by decide) distinct2 valid2

private def table3 : List (Finset Key × Dial) :=
  [({2,4,5},⟨1,by decide⟩),
   ({2,3,6},⟨8,by decide⟩),
   ({1,4,6},⟨4,by decide⟩),
   ({0,5,6},⟨1,by decide⟩),
   ({1,3,7},⟨5,by decide⟩),
   ({0,4,7},⟨4,by decide⟩),
   ({1,2,8},⟨2,by decide⟩),
   ({0,3,8},⟨2,by decide⟩),
   ({0,2,9},⟨3,by decide⟩),
   ({6,7,9},⟨10,by decide⟩),
   ({5,8,9},⟨3,by decide⟩),
   ({0,1,10},⟨5,by decide⟩),
   ({5,7,10},⟨7,by decide⟩),
   ({4,8,10},⟨6,by decide⟩),
   ({3,9,10},⟨9,by decide⟩)]

private theorem distinct3 : (table3.map (fun x => digitCode x.1)).Nodup := by
  decide +kernel

private theorem valid3 : ∀ x ∈ table3, certifies 3 x := by
  simp only [table3, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem letters_three : Heads 3 :=
  cover_table (by decide) (by decide) table3 (by decide) distinct3 valid3

private def table4 : List (Finset Key × Dial) :=
  [({1,2,3,5},⟨1,by decide⟩),
   ({0,2,4,5},⟨1,by decide⟩),
   ({0,2,3,6},⟨8,by decide⟩),
   ({0,1,4,6},⟨4,by decide⟩),
   ({0,1,3,7},⟨5,by decide⟩),
   ({4,5,6,7},⟨1,by decide⟩),
   ({0,1,2,8},⟨2,by decide⟩),
   ({3,5,6,8},⟨1,by decide⟩),
   ({3,4,7,8},⟨2,by decide⟩),
   ({2,5,7,8},⟨7,by decide⟩),
   ({1,6,7,8},⟨2,by decide⟩),
   ({3,4,6,9},⟨4,by decide⟩),
   ({2,5,6,9},⟨3,by decide⟩),
   ({2,4,7,9},⟨4,by decide⟩),
   ({1,5,7,9},⟨5,by decide⟩),
   ({0,6,7,9},⟨10,by decide⟩),
   ({2,3,8,9},⟨2,by decide⟩),
   ({1,4,8,9},⟨3,by decide⟩),
   ({0,5,8,9},⟨3,by decide⟩),
   ({3,4,5,10},⟨9,by decide⟩),
   ({2,4,6,10},⟨6,by decide⟩),
   ({1,5,6,10},⟨5,by decide⟩),
   ({2,3,7,10},⟨8,by decide⟩),
   ({1,4,7,10},⟨4,by decide⟩),
   ({0,5,7,10},⟨7,by decide⟩),
   ({1,3,8,10},⟨5,by decide⟩),
   ({0,4,8,10},⟨6,by decide⟩),
   ({1,2,9,10},⟨3,by decide⟩),
   ({0,3,9,10},⟨9,by decide⟩),
   ({6,8,9,10},⟨10,by decide⟩)]

private theorem distinct4 : (table4.map (fun x => digitCode x.1)).Nodup := by
  decide +kernel

private theorem valid4 : ∀ x ∈ table4, certifies 4 x := by
  simp only [table4, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem letters_four : Heads 4 :=
  cover_table (by decide) (by decide) table4 (by decide) distinct4 valid4

private def table5 : List (Finset Key × Dial) :=
  [({0,1,2,3,5},⟨1,by decide⟩),
   ({2,3,4,6,7},⟨1,by decide⟩),
   ({1,3,5,6,7},⟨1,by decide⟩),
   ({0,4,5,6,7},⟨1,by decide⟩),
   ({2,3,4,5,8},⟨9,by decide⟩),
   ({1,3,4,6,8},⟨6,by decide⟩),
   ({1,2,5,6,8},⟨3,by decide⟩),
   ({0,3,5,6,8},⟨1,by decide⟩),
   ({1,2,4,7,8},⟨7,by decide⟩),
   ({0,3,4,7,8},⟨2,by decide⟩),
   ({0,2,5,7,8},⟨7,by decide⟩),
   ({0,1,6,7,8},⟨2,by decide⟩),
   ({1,3,4,5,9},⟨1,by decide⟩),
   ({1,2,4,6,9},⟨3,by decide⟩),
   ({0,3,4,6,9},⟨4,by decide⟩),
   ({0,2,5,6,9},⟨3,by decide⟩),
   ({1,2,3,7,9},⟨2,by decide⟩),
   ({0,2,4,7,9},⟨4,by decide⟩),
   ({0,1,5,7,9},⟨5,by decide⟩),
   ({0,2,3,8,9},⟨2,by decide⟩),
   ({0,1,4,8,9},⟨3,by decide⟩),
   ({4,5,7,8,9},⟨10,by decide⟩),
   ({3,6,7,8,9},⟨2,by decide⟩),
   ({1,2,4,5,10},⟨7,by decide⟩),
   ({0,3,4,5,10},⟨9,by decide⟩),
   ({1,2,3,6,10},⟨6,by decide⟩),
   ({0,2,4,6,10},⟨6,by decide⟩),
   ({0,1,5,6,10},⟨5,by decide⟩),
   ({0,2,3,7,10},⟨8,by decide⟩),
   ({0,1,4,7,10},⟨4,by decide⟩),
   ({0,1,3,8,10},⟨5,by decide⟩),
   ({4,5,6,8,10},⟨10,by decide⟩),
   ({3,5,7,8,10},⟨5,by decide⟩),
   ({2,6,7,8,10},⟨2,by decide⟩),
   ({0,1,2,9,10},⟨3,by decide⟩),
   ({3,5,6,9,10},⟨8,by decide⟩),
   ({3,4,7,9,10},⟨4,by decide⟩),
   ({2,5,7,9,10},⟨8,by decide⟩),
   ({1,6,7,9,10},⟨4,by decide⟩),
   ({2,4,8,9,10},⟨9,by decide⟩),
   ({1,5,8,9,10},⟨5,by decide⟩),
   ({0,6,8,9,10},⟨10,by decide⟩)]

private theorem distinct5 : (table5.map (fun x => digitCode x.1)).Nodup := by
  decide +kernel

private theorem valid5 : ∀ x ∈ table5, certifies 5 x := by
  simp only [table5, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem letters_five : Heads 5 :=
  cover_table (by decide) (by decide) table5 (by decide) distinct5 valid5

theorem all_letters {r : ℕ} (lo : 2≤r) (hi : r≤5) : Heads r := by
  have cases6 : ∀ i : Fin 6, 2 ≤ i.val →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by decide +kernel
  have h : r=2 ∨ r=3 ∨ r=4 ∨ r=5 :=
    cases6 ⟨r, Nat.lt_succ_of_le hi⟩ lo
  rcases h with rfl|rfl|rfl|rfl
  · exact letters_two
  · exact letters_three
  · exact letters_four
  · exact letters_five

theorem ticket_letter {r : ℕ} {P : Tile} (lo : 2≤r) (hi : r≤5)
    (p : Ready r P) (l : Lead P) : P.1∈letters r :=
  all_letters lo hi P.1 (in_bunch p.1) p.2.2 (lead_head l)

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
