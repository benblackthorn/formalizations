module

public import ConductorDescent.SmallNorm.EdgeRatios
public import ConductorDescent.Applications.LengthCycles
import ConductorDescent.SmallNorm.OutsideResidues
import ConductorDescent.SmallNorm.InverseCounts

/-!
# An outside cycle forces a common set of ratios

Erase the identity from the projected labels. Every remaining label
is a ratio of block labels, distinct from its inverse. At each lag
the multiplicities below seven obey a common congruence modulo five.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m b : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {w v : Fin 3 → ℕ} {Q : Finset ℂ}

/-- Conditions forced by a projected cycle with at least b letters. -/
structure OutsideEdges (L : PowerPartition m A w) (R : PowerPartition m B v)
    (b : ℕ) (Q : Finset ℂ) : Prop where
  large : b ≤ Q.card + 1
  covered : Q ⊆ (edges 3 3).image (edgeRatio L R)
  nonbase : ∀ c ∈ Q, c ≠ 1
  reversed : ∀ c ∈ Q, c⁻¹ ∈ Q
  distinct : ∀ c ∈ Q, c⁻¹ ≠ c
  reached : ∀ c ∈ Q, ∃ t, 0 < powerCount m c (rowBag (correctedList A B t))
  residue : ∀ c ∈ Q, ∀ d ∈ Q, ∀ t,
    powerCount m c (rowBag (correctedList A B t)) < 7 →
    powerCount m d (rowBag (correctedList A B t)) < 7 →
    powerCount m c (rowBag (correctedList A B t)) % 5 =
      powerCount m d (rowBag (correctedList A B t)) % 5

omit [Group G] in
private theorem edge_reverse (L : PowerPartition m A w) (R : PowerPartition m B v)
    (c : ℂ) (mem : c ∈ insert 1 ((edges 3 3).image (edgeRatio L R))) :
    c⁻¹ ∈ insert 1 ((edges 3 3).image (edgeRatio L R)) := by
  rcases mem_insert.mp mem with e | h
  · simp [e]
  apply mem_insert_of_mem
  obtain ⟨⟨i, j⟩ | ⟨i, j⟩, he, rfl⟩ := mem_image.mp h
  · have ne := (mem_offDiag.mp (inl_mem_disjSum.mp he)).2.2
    exact mem_image.mpr ⟨.inl (j, i), inl_mem_disjSum.mpr (mem_offDiag.mpr
      ⟨mem_univ _, mem_univ _, ne.symm⟩), (inv_div _ _).symm⟩
  have ne := (mem_offDiag.mp (inr_mem_disjSum.mp he)).2.2
  exact mem_image.mpr ⟨.inr (j, i), inr_mem_disjSum.mpr (mem_offDiag.mpr
    ⟨mem_univ _, mem_univ _, ne.symm⟩), (inv_div _ _).symm⟩

private theorem forced (ho : Odd k) (least : 5 = k.minFac) (dv : 35 ∣ m)
    (hA : IsRow k A) (hB : IsRow k B)
    (L : PowerPartition m A w) (R : PowerPartition m B v)
    (lags : ∀ t, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    {q : ℕ} (qp : q.Prime) (qd : q ∣ k) (out : ¬ q ∣ m) (bound : b ≤ q)
    {a : ℂ} (ha : a ∈ roots k) {t : G} (sub : cycleBag q a ≤ rowBag (correctedList A B t)) :
    OutsideEdges L R b ((powerImage m (cycleBag q a)).erase 1) := by
  let T := insert 1 ((edges 3 3).image (edgeRatio L R))
  have cap : T.card ≤ 13 := (card_insert_le _ _).trans (Nat.succ_le_succ
    (card_image_le.trans (show (edges 3 3).card ≤ 12 by decide)))
  have large := high_prime least dv qp qd out
  have cop := qp.coprime_iff_not_dvd.mpr out
  have hit : powerImage m (cycleBag q a) ⊆ T :=
    (labels_mono m sub).trans (cover_edges ho.pos hA hB L R t)
  constructor
  · by_cases h : 1 ∈ powerImage m (cycleBag q a)
    · rw [card_erase_of_mem h, labels_exact ho.pos ha qp cop]
      omega
    rw [erase_eq_of_notMem h, labels_exact ho.pos ha qp cop]
    omega
  · exact fun _ hx => (mem_insert.mp (hit (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  · exact fun _ h => (mem_erase.mp h).1
  · intro z hz
    obtain ⟨ne, mem⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨inv_ne_one.mpr ne,
      outside_inverse ho.pos qp large cop ha cap hit (edge_reverse L R) mem⟩
  · intro z hz
    obtain ⟨ne, mem⟩ := mem_erase.mp hz
    exact outside_not_fixed ho qp qd cop ha mem ne
  · exact fun _ h => ⟨t, Multiset.count_pos.mpr
      (Multiset.mem_toFinset.mp (labels_mono m sub (mem_erase.mp h).2))⟩
  intro c hc d hd s l r
  by_cases e : s = 1
  · rw [e, away_identity ho.pos hA hB (mem_erase.mp hc).1,
      away_identity ho.pos hA hB (mem_erase.mp hd).1]
  exact outside_residue ho.pos least dv qp large cop ha cap hit (mem_erase.mp hc).2
    (mem_erase.mp hd).2 (lags s e) (cover_edges ho.pos hA hB L R s) l r

/-- Prove a restriction on every lag by excluding the common ratio set. -/
theorem edge_lengths (ho : Odd k) (least : 5 = k.minFac) (dv : 35 ∣ m)
    (hA : IsRow k A) (hB : IsRow k B)
    (L : PowerPartition m A w) (R : PowerPartition m B v)
    (lags : ∀ t, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    {P : ℕ → Prop} (outside : ∀ q : ℕ, q.Prime → q ∣ k → ¬ P q → ¬ q ∣ m ∧ b ≤ q)
    (exclude : ∀ Q, ¬ OutsideEdges L R b Q) (t : G) (ne : t ≠ 1) :
    LengthCycles k P (rowBag (correctedList A B t)) := by
  suffices ∀ X ≤ rowBag (correctedList A B t), Cycles k X → LengthCycles k P X from
    this _ le_rfl (lags t ne)
  intro X sub cyc
  induction cyc with
  | nil => exact .nil
  | cons q a qp qd ha _ ih =>
    refine .cons q a qp qd ha ?_ (ih (le_add_self.trans sub))
    by_contra bad
    obtain ⟨out, bound⟩ := outside q qp qd bad
    exact exclude _ (forced ho least dv hA hB L R lags qp qd out bound ha
      (le_self_add.trans sub))

end ConductorDescent.SmallNorm
