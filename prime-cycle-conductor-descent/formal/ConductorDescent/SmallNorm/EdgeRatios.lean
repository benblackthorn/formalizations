module

public import ConductorDescent.SmallNorm.PowerPartition
public import ConductorDescent.Interval.LagCounts
public import ConductorDescent.Interval.BlockCrossings

/-!
# Directed block ratios at a lag

Both diagonal classes give the base label. A nonbase label attained
by exactly one directed edge counts all crossings in that direction.
At a fixed lag their number is bounded by either endpoint size.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m n r : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {w : Fin n → ℕ} {v : Fin r → ℕ} {c : ℂ}

/-- A directed pair of blocks in one of the two rows. -/
abbrev Edge (n r : ℕ) := (Fin n × Fin n) ⊕ (Fin r × Fin r)

/-- Ordered pairs of different blocks, counted separately by row. -/
@[expose]
def edges (n r : ℕ) : Finset (Edge n r) := univ.offDiag.disjSum univ.offDiag

/-- The two endpoint sizes. -/
@[expose]
def edgeSizes (w : Fin n → ℕ) (v : Fin r → ℕ) : Edge n r → ℕ × ℕ :=
  Sum.elim (fun e => (w e.1, w e.2)) (fun e => (v e.1, v e.2))

/-- The ratio of the two endpoint labels. -/
@[expose]
noncomputable def edgeRatio (L : PowerPartition m A w) (R : PowerPartition m B v) :
    Edge n r → ℂ :=
  Sum.elim (fun e => L.value e.1 / L.value e.2) (fun e => R.value e.1 / R.value e.2)

theorem at_sites (hk : 0 < k) (hA : IsRow k A) (L : PowerPartition m A w)
    (x y : G) (ne : c ≠ 1) :
    (A x * star (A y)) ^ m = c ↔ L.site x ≠ L.site y ∧
      L.value (L.site x) / L.value (L.site y) = c := by
  have nz : L.value (L.site y) ≠ 0 := by
    rw [← L.powered]
    exact pow_ne_zero _ (letter_ne_zero hk.ne' (hA y))
  rw [star_eq_inv hk.ne' (hA y), ← div_eq_mul_inv, div_pow, L.powered, L.powered]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  intro same
  apply ne
  rw [← h, same, div_self nz]

variable [Group G]

/-- All projected lags use the same set of possible labels. -/
theorem cover_edges (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (L : PowerPartition m A w) (R : PowerPartition m B v) (t : G) :
    powerImage m (rowBag (correctedList A B t)) ⊆
      insert 1 ((edges n r).image (edgeRatio L R)) := by
  intro z hz
  by_cases ne : z = 1
  · exact mem_insert.mpr (.inl ne)
  refine mem_insert.mpr (.inr (mem_image.mpr ?_))
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
  rcases i with (_ | x) | (_ | x)
  · exact (ne (e.symm.trans (one_pow m))).elim
  · obtain ⟨diff, val⟩ := (at_sites hk hA L x (x * t) ne).mp e
    exact ⟨.inl (_, _), inl_mem_disjSum.mpr
      (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, diff⟩), val⟩
  · exact (ne (e.symm.trans (one_pow m))).elim
  obtain ⟨diff, val⟩ := (at_sites hk hB R x (x * t) ne).mp e
  exact ⟨.inr (_, _), inr_mem_disjSum.mpr
    (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, diff⟩), val⟩

theorem away_count (ne : c ≠ 1) (t : G) :
    powerCount m c (rowBag (correctedList A B t)) =
      powerCount m c (products t A) + powerCount m c (products t B) := by
  rw [powerCount_row, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
    products, products, powerCount_row, powerCount_row]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_pow, ite_eq_right (Ne.symm ne), zero_add]
  rfl

theorem no_edge (hk : 0 < k) (hA : IsRow k A) (L : PowerPartition m A w) (ne : c ≠ 1)
    (absent : ∀ i j, i ≠ j → L.value i / L.value j ≠ c) (t : G) :
    powerCount m c (products t A) = 0 := by
  rw [products, powerCount_row]
  exact sum_eq_zero fun x _ => ite_eq_right fun eq =>
    (at_sites hk hA L x (x * t) ne).mp eq |>.elim (absent _ _)

private theorem one_edge (hk : 0 < k) (hA : IsRow k A) (L : PowerPartition m A w) (ne : c ≠ 1)
    {i j : Fin n} (diff : i ≠ j) (eq : L.value i / L.value j = c)
    (unique : ∀ x y, x ≠ y → L.value x / L.value y = c → (x, y) = (i, j)) :
    ∃ S T : Finset G, Disjoint S T ∧ (S.card, T.card) = (w i, w j) ∧
      ∀ t, powerCount m c (products t A) = cuts S T t := by
  let S := univ.filter fun x => L.site x = i
  let T := univ.filter fun x => L.site x = j
  refine ⟨S, T, ?_, Prod.ext (L.width i) (L.width j), ?_⟩
  · exact disjoint_left.mpr fun _ hx hy =>
      diff ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  intro t
  have at_lag (x : G) : (A x * star (A (x * t))) ^ m = c ↔
      L.site x = i ∧ L.site (x * t) = j := by
    rw [at_sites hk hA L x (x * t) ne]
    refine ⟨fun h => Prod.mk.inj (unique _ _ h.1 h.2), ?_⟩
    rintro ⟨hx, hy⟩
    rw [hx, hy]
    exact ⟨diff, eq⟩
  rw [products, powerCount_row, cuts]
  simp only [S, T, filter_filter, mem_filter, mem_univ, true_and, card_filter, at_lag]

/-- A unique nonbase ratio forces the crossing counts of one pair
of blocks at every lag. -/
theorem edge_cuts (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (L : PowerPartition m A w) (R : PowerPartition m B v)
    {e : Edge n r} (mem : e ∈ edges n r) (ne : c ≠ 1) (ratio : edgeRatio L R e = c)
    (unique : ∀ d ∈ edges n r, edgeRatio L R d = c → d = e) :
    ∃ S T : Finset G, Disjoint S T ∧ (S.card, T.card) = edgeSizes w v e ∧
      ∀ t, powerCount m c (rowBag (correctedList A B t)) = cuts S T t := by
  have l (i j : Fin n) (diff : i ≠ j) : Sum.inl (i, j) ∈ edges n r :=
    inl_mem_disjSum.mpr (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, diff⟩)
  have right (i j : Fin r) (diff : i ≠ j) : Sum.inr (i, j) ∈ edges n r :=
    inr_mem_disjSum.mpr (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, diff⟩)
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · obtain ⟨S, T, dis, card, cut⟩ := one_edge hk hA L ne
      (mem_offDiag.mp (inl_mem_disjSum.mp mem)).2.2 ratio
      (fun x y h eq => Sum.inl.inj (unique _ (l x y h) eq))
    have empty := no_edge hk hB R ne (fun x y h eq => by cases unique _ (right x y h) eq)
    exact ⟨S, T, dis, card, fun t => by rw [away_count ne, empty, add_zero, cut]⟩
  obtain ⟨S, T, dis, card, cut⟩ := one_edge hk hB R ne
    (mem_offDiag.mp (inr_mem_disjSum.mp mem)).2.2 ratio
    (fun x y h eq => Sum.inr.inj (unique _ (right x y h) eq))
  have empty := no_edge hk hA L ne (fun x y h eq => by cases unique _ (l x y h) eq)
  exact ⟨S, T, dis, card, fun t => by rw [away_count ne, empty, zero_add, cut]⟩

end ConductorDescent.SmallNorm
