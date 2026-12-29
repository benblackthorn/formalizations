module

public import Cyc22FixtureSeparation

public section

/- A conditional consumer, not a decision over 9-by-9 masks. The
input cards concern the three geometric fibres BEFORE testing rank. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover
open scoped Classical Matrix

/-- Natural-valued statistic of a single shore. -/
abbrev Stat := Shore → ℕ

/-- Bounds pairing each parity majority with the opposite overlap count. -/
@[expose] def Fits (majority doubles : Stat) (w : Mask) : Prop :=
  majority w.1 + doubles w.2 ≤ w.2.card ∧ doubles w.1 + majority w.2 ≤ w.2.card

/-- Row majority eight and column majority between five and seven. -/
@[expose] def Front (majority : Stat) (w : Mask) : Prop :=
  majority w.1 = 8 ∧ 5 ≤ majority w.2 ∧ majority w.2 < 8

/-- Exchange of the two shores of a mask. -/
def flip (w : Mask) : Mask := (w.2,w.1)
/-- Members of a mask family satisfying the forward majority bounds. -/
@[expose]
def directed (majority : Stat) (P : Finset Mask) := P.filter (Front majority)
/-- Masks meeting the majority bounds in at least one orientation. -/
def both (majority : Stat) (P : Finset Mask) :=
  P.filter fun w => Front majority w ∨ Front majority (flip w)

/-- Fitting forward masks in the orbit of a specified prototype. -/
@[expose] def fibre (majority doubles : Stat) (S : Finset Mask) (X Y : Nine) :=
  S.filter fun w => Fits majority doubles w ∧ Front majority w ∧ On w X Y

variable {K : Type} [Field K]

/-- S is the ordered shape and P its positive sites. Nothing here
identifies either by cardinality alone. -/
structure Readout (q : K) (majority doubles : Stat) (S P : Finset Mask) : Prop where
  shape : ∀ w, w ∈ S ↔ w.1.card = 9 ∧ w.2.card = 9
  member : ∀ w, w ∈ P ↔ w ∈ S ∧ Fits majority doubles w ∧ physical q w < w.1.card

/-- Explicit missing direction of the signed moment classification.
It includes second majorities 7 and 6, not just the surviving 5. -/
@[expose]
def Necessary (q : K) (majority doubles : Stat) (S : Finset Mask) : Prop :=
  ∀ w ∈ S, Fits majority doubles w → Front majority w → physical q w < 9 →
    On w U V ∨ On w OuterAP.X OuterAP.Y ∨ On w Skew.X Skew.Y

variable {q : K} {m d : Stat} {S P : Finset Mask}

private theorem reverse_rank (q : K) (w : Mask) :
    physical q (flip w) = physical q w := by
  have eq : table q (key w.2) (key w.1) = (table q (key w.1) (key w.2))ᵀ := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun n : ℕ => q^n)
      (Nat.mul_comm (key w.2 i).val (key w.1 j).val)
  change (table q (key w.2) (key w.1)).rank = (table q (key w.1) (key w.2)).rank
  rw [eq, Matrix.rank_transpose]

private theorem flip_mem (r : Readout q m d S P) (w : Mask) (h : w ∈ P) :
    flip w ∈ P := by
  rcases (r.member w).mp h with ⟨hs,hf,hr⟩
  obtain ⟨h1,h2⟩ := (r.shape w).mp hs
  have e := h1.trans h2.symm
  refine (r.member _).mpr ⟨(r.shape _).mpr ⟨h2,h1⟩, ?_, ?_⟩
  · constructor
    · change m w.2 + d w.1 ≤ w.1.card
      rw [Nat.add_comm,e]
      exact hf.2
    · change d w.2 + m w.1 ≤ w.1.card
      rw [Nat.add_comm,e]
      exact hf.1
  · change physical q (flip w) < w.2.card
    rw [reverse_rank, ← e]
    exact hr

private def reverseLabels : Mask ↪ Mask :=
  ⟨flip,fun {x y} h => show x = y from congrArg flip h⟩

theorem both_card (r : Readout q m d S P) :
    (both m P).card = (directed m P).card + (directed m P).card := by
  have eq : both m P = directed m P ∪ (directed m P).map reverseLabels := by
    ext w
    simp only [both,directed,Finset.mem_filter,Finset.mem_union,Finset.mem_map]
    constructor
    · rintro ⟨hw,h|h⟩
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr ⟨flip w,⟨flip_mem r w hw,h⟩,rfl⟩
    · rintro (⟨hw,h⟩|⟨v,⟨hv,h⟩,rfl⟩)
      · exact ⟨hw,Or.inl h⟩
      · exact ⟨flip_mem r v hv,Or.inr h⟩
  have dis : Disjoint (directed m P) ((directed m P).map reverseLabels) := by
    apply Finset.disjoint_left.mpr
    intro w hw hv
    obtain ⟨v,hv₀,rfl⟩ := Finset.mem_map.mp hv
    have lt := (Finset.mem_filter.mp hv₀).2.2.2
    have same : m v.2 = 8 := (Finset.mem_filter.mp hw).2.1
    exact (Nat.ne_of_lt lt) same
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_map]

variable [CharZero K]

private theorem from_fibre (hq : IsPrimitiveRoot q 22) (r : Readout q m d S P)
    {X Y : Nine} (kind : Prototype X Y) {w : Mask}
    (hw : w ∈ fibre m d S X Y) : w ∈ directed m P := by
  rcases Finset.mem_filter.mp hw with ⟨hs,hf,front,ho⟩
  have rank := On.rank hq kind ho
  have size := ((r.shape w).mp hs).1
  exact Finset.mem_filter.mpr ⟨(r.member w).mpr ⟨hs,hf,by omega⟩,front⟩

/-- Union of the fitting forward families of all three prototypes. -/
def covered (m d : Stat) (S : Finset Mask) : Finset Mask :=
  fibre m d S U V ∪ (fibre m d S OuterAP.X OuterAP.Y ∪ fibre m d S Skew.X Skew.Y)

theorem included (hq : IsPrimitiveRoot q 22) (r : Readout q m d S P) :
    covered m d S ⊆ directed m P := by
  intro w hw
  rw [covered, Finset.mem_union, Finset.mem_union] at hw
  rcases hw with ha|hb|hc
  · exact from_fibre hq r (Or.inl ⟨rfl,rfl⟩) ha
  · exact from_fibre hq r (Or.inr (Or.inl ⟨rfl,rfl⟩)) hb
  · exact from_fibre hq r (Or.inr (Or.inr ⟨rfl,rfl⟩)) hc

theorem partition_iff (hq : IsPrimitiveRoot q 22) (r : Readout q m d S P) :
    covered m d S = directed m P ↔ Necessary q m d S := by
  constructor
  · intro eq w hs hf front drop
    have size := ((r.shape w).mp hs).1
    have hw : w ∈ directed m P :=
      Finset.mem_filter.mpr ⟨(r.member w).mpr ⟨hs,hf,by omega⟩,front⟩
    rw [← eq, covered, Finset.mem_union, Finset.mem_union] at hw
    rcases hw with ha|hb|hc
    · exact Or.inl (Finset.mem_filter.mp ha).2.2.2
    · exact Or.inr (Or.inl (Finset.mem_filter.mp hb).2.2.2)
    · exact Or.inr (Or.inr (Finset.mem_filter.mp hc).2.2.2)
  · intro need
    apply Finset.ext
    intro w
    refine ⟨fun h => included hq r h, ?_⟩
    intro hw
    obtain ⟨hp,front⟩ := Finset.mem_filter.mp hw
    obtain ⟨hs,hf,drop⟩ := (r.member w).mp hp
    rw [((r.shape w).mp hs).1] at drop
    rw [covered, Finset.mem_union, Finset.mem_union]
    rcases need w hs hf front drop with ha|hb|hc
    · exact Or.inl (Finset.mem_filter.mpr ⟨hs,hf,front,ha⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hs,hf,front,hb⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hs,hf,front,hc⟩))

theorem fibre_cards_iff (hq : IsPrimitiveRoot q 22) (r : Readout q m d S P)
    (ha : (fibre m d S U V).card = 24200)
    (hb : (fibre m d S OuterAP.X OuterAP.Y).card = 48400)
    (hc : (fibre m d S Skew.X Skew.Y).card = 48400) :
    ((directed m P).card = 121000 ∧ (both m P).card = 242000) ↔
      Necessary q m d S := by
  have disA : Disjoint (fibre m d S U V)
      (fibre m d S OuterAP.X OuterAP.Y ∪ fibre m d S Skew.X Skew.Y) := by
    apply Finset.disjoint_left.mpr
    intro w x y
    have h := (Finset.mem_filter.mp x).2.2.2
    rcases Finset.mem_union.mp y with b|c
    · exact separateA h (Finset.mem_filter.mp b).2.2.2
    · exact separateA h (Finset.mem_filter.mp c).2.2.2
  have disBC : Disjoint (fibre m d S OuterAP.X OuterAP.Y)
      (fibre m d S Skew.X Skew.Y) := by
    apply Finset.disjoint_left.mpr
    intro w b c
    exact separateBC (Finset.mem_filter.mp b).2.2.2 (Finset.mem_filter.mp c).2.2.2
  have three : (covered m d S).card = 121000 := by
    rw [covered, Finset.card_union_of_disjoint disA,
      Finset.card_union_of_disjoint disBC, ha, hb, hc]
  constructor
  · rintro ⟨one,_⟩
    exact (partition_iff hq r).mp (Finset.eq_of_subset_of_card_le
      (included hq r) (by simpa only [one,three] using (Nat.le_refl 121000)))
  · intro need
    have eq := (partition_iff hq r).mpr need
    rw [eq] at three
    exact ⟨three,by rw [both_card r, three]⟩

end Cyc22.Eleven.Fixture.Transport.Cover
end
