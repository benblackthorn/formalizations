module

public import ConductorDescent.Interval.MixedRows
import ConductorDescent.Interval.MixedAction
import ConductorDescent.Interval.MixedFibres
import ConductorDescent.Interval.TernaryClasses
import ConductorDescent.Interval.TernaryExtension
import ConductorDescent.Interval.Counting

/-!
# Three complete classes at order eight

The two ternary classes and the mixed orbit are classes for the full
equivalence over any odd multiple of fifteen. Count projection fibres
on their union. These counts give lower bounds in the entire alphabet
without assuming that the displayed classes exhaust it.
-/

public section

namespace ConductorDescent.Interval.Eight

open Mixed

variable {k : ℕ}

private theorem ternary_and_mixed {X Y M : Set (CyclicPair 8)}
    (hx : X ∈ cyclicClasses k 8) (hy : Y ∈ cyclicClasses k 8) (hm : M ∈ cyclicClasses k 8)
    (cx : X.encard = 128) (cy : Y.encard = 256) (cm : M.encard = 2048) :
    Disjoint X Y ∧ Disjoint (X ∪ Y) M := by
  have xy := disjoint_classes hx hy (by rw [cx, cy]; norm_num)
  have xm := disjoint_classes hx hm (by rw [cx, cm]; norm_num)
  have ym := disjoint_classes hy hm (by rw [cy, cm]; norm_num)
  exact ⟨xy, Set.disjoint_union_left.mpr ⟨xm, ym⟩⟩

private theorem add_ternary_point (hk : 0 < k) (d : 3 ∣ k)
    {M : Set (CyclicPair 8)} (sep : Disjoint (normalizedPairs 3 (CyclicTime 8)) M)
    {P : CyclicPair 8} (hp : P ∈ normalizedPairs 3 (CyclicTime 8)) :
    {Q ∈ normalizedPairs 3 (CyclicTime 8) ∪ M | projectAtEight k Q = P}.encard =
      1 + {Q ∈ M | projectAtEight k Q = P}.encard := by
  have eq : {Q ∈ normalizedPairs 3 (CyclicTime 8) ∪ M | projectAtEight k Q = P} =
      {P} ∪ {Q ∈ M | projectAtEight k Q = P} := by
    ext Q
    constructor
    · rintro ⟨h | h, e⟩
      · exact .inl ((ternary_fixed hk d Q h).symm.trans e)
      · exact .inr ⟨h, e⟩
    · rintro (e | ⟨h, f⟩)
      · obtain rfl := Set.mem_singleton_iff.mp e
        exact ⟨.inl hp, ternary_fixed hk d _ hp⟩
      · exact ⟨.inr h, f⟩
  have dis : Disjoint {P} {Q ∈ M | projectAtEight k Q = P} :=
    sep.mono (Set.singleton_subset_iff.mpr hp) (fun _ h => h.1)
  rw [eq, Set.encard_union_eq dis, Set.encard_singleton]

/-- The classes have sizes 128, 256 and 2048. The eight mixed lifts plus
the ternary point give nine points over each member of the larger ternary
class. Both fibre assertions here concern the union of the three classes. -/
theorem three_classes (ξ : ℂ) (h : IsPrimitiveRoot ξ 15) :
    let X := Ternary.small (ξ ^ 5)
    let Y := Ternary.large (ξ ^ 5)
    let M := orbit ξ
    let T := normalizedPairs 3 (CyclicTime 8)
    TernaryClassesAtEight X Y ∧ T.encard = 384 ∧ T = X ∪ Y ∧
    ∀ k : ℕ, 15 ∣ k → Odd k →
      let N := normalizedPairs k (CyclicTime 8)
      {X, Y, M} ⊆ cyclicClasses k 8 ∧
      (eightRow ξ left, eightRow ξ right) ∈ M ∧
      M ⊆ N \ T ∧ M.encard = 2048 ∧
      (∀ Q ∈ M, rowConductor Q.1 = 15 ∧ rowConductor Q.2 = 15) ∧
      (∀ Q ∈ T, projectAtEight k Q = Q) ∧ projectAtEight k '' M = Y ∧
      (∀ P ∈ X, {Q ∈ T ∪ M | projectAtEight k Q = P}.encard = 1) ∧
      (∀ P ∈ Y, {Q ∈ T ∪ M | projectAtEight k Q = P}.encard = 9) ∧
      T ∪ M ⊆ N ∧ (T ∪ M).encard = 2432 ∧ 2432 ≤ N.encard := by
  intro X Y M T
  have root : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
  have classes : TernaryClassesAtEight X Y := (Ternary.class_table root).1
  have tx : X ∈ cyclicClasses 3 8 := by rw [classes.1]; simp
  have ty : Y ∈ cyclicClasses 3 8 := by rw [classes.1]; simp
  have xt : X ⊆ T := normalized_of_class tx
  have yt : Y ⊆ T := normalized_of_class ty
  have eq : T = X ∪ Y :=
    Set.Subset.antisymm (fun _ hq => Ternary.covers root hq) (Set.union_subset xt yt)
  have total : T.encard = 384 := Ternary.total root
  refine ⟨classes, total, eq, ?_⟩
  intro k dv ko N
  have d : 3 ∣ k := (show 3 ∣ 15 by decide).trans dv
  have hx := ternary_class_mem ko d tx
  have hy := ternary_class_mem ko d ty
  obtain ⟨hm, start⟩ := orbit_class h ko dv
  have cm : M.encard = 2048 := orbit_size h
  obtain ⟨xy, sep⟩ := ternary_and_mixed hx hy hm classes.2.1 classes.2.2 cm
  have dis : Disjoint T M := eq.symm ▸ sep
  have mn : M ⊆ N := normalized_of_class hm
  have image : projectAtEight k '' M = Y := projection_image h ko.pos dv
  have incl : T ∪ M ⊆ N := Set.union_subset (normalized_mono d) mn
  have size : (T ∪ M).encard = 2432 := by
    rw [Set.encard_union_eq dis, total, cm]
    norm_num
  refine ⟨?_, start, ?_, cm, conductors h, ternary_fixed ko.pos d, image, ?_, ?_, incl, size,
    size.ge.trans (Set.encard_mono incl)⟩
  · exact Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hm))
  · exact fun _ hit => ⟨mn hit, fun tern => Set.disjoint_left.mp dis tern hit⟩
  · intro P hp
    have empty : {Q ∈ M | projectAtEight k Q = P} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro Q ⟨hq, proj⟩
      apply Set.disjoint_left.mp xy hp
      rw [← image]
      exact ⟨Q, hq, proj⟩
    rw [add_ternary_point ko.pos d dis (xt hp), empty, Set.encard_empty, add_zero]
  · intro P hp
    rw [add_ternary_point ko.pos d dis (yt hp), orbit_fibre h ko.pos dv hp]
    norm_num

end ConductorDescent.Interval.Eight
