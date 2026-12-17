module

public import PSSelect
import PSRare
import Mathlib.Algebra.Field.ZMod

/-! Selecting independent evaluations on a small set of coordinates. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a d m l L k q h r : ℕ}

private theorem independent_indices {ι E : Type} [Fintype ι] [AddCommGroup E] [Module F E]
    (v : ι → E) (hsize : l ≤ spanDim (Set.range v)) :
    ∃ I : Finset ι, I.card = l ∧ LinearIndepOn F v (I : Set ι) := by
  obtain ⟨κ, f, hf, hspan, hind⟩ := exists_linearIndependent' F v
  let _ := Fintype.ofInjective f hf
  let B := Finset.univ.map (⟨f, hf⟩ : κ ↪ ι)
  have hB : B.card = spanDim (Set.range v) := by
    rw [spanDim, ← hspan, finrank_span_eq_card hind]
    exact (Finset.card_map _).trans Finset.card_univ
  have hbase : LinearIndepOn F v (B : Set ι) := by
    rw [show (B : Set ι) = Set.range f by
      unfold B
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rfl]
    exact (linearIndepOn_range_iff hf v).mpr hind
  obtain ⟨I, hIB, hI⟩ := Finset.exists_subset_card_eq (hsize.trans_eq hB.symm)
  exact ⟨I, hI, hbase.mono hIB⟩

private theorem label_count_pos (d : ℕ) : 0 < Fintype.card (Term (300 * d) d) :=
  Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩

private def residue (hd : 2 ≤ d) (p : Fin a) : Fin (300 * d) :=
  ⟨p.val % (300 * d), Nat.mod_lt _ (by omega)⟩

private theorem residue_bound (hd : 2 ≤ d) (ha : 300 * d ≤ a)
    (b : Term (300 * d) d) :
    300 * (Finset.univ.filter fun p : Fin a => residue hd p ∈ b.val).card ≤ 2 * a := by
  let N := 300 * d
  let B := Finset.univ.filter fun p : Fin a => residue hd p ∈ b.val
  have hcard : B.card ≤ (b.val ×ˢ Finset.range (a / N + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Fin a => (residue hd p, p.val / N))
    · intro p hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right p.isLt.le))⟩
    · intro p _ t _ heq
      have h1 : p.val % N = t.val % N := congrArg (fun x => x.1.val) heq
      have h2 : p.val / N = t.val / N := congrArg Prod.snd heq
      apply Fin.ext
      exact (Nat.div_add_mod p.val N).symm.trans
        (by rw [h1, h2, Nat.div_add_mod])
  rw [Finset.card_product, Finset.card_range] at hcard
  calc
    300 * B.card ≤ 300 * (d * (a / N + 1)) :=
      Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul_right _ b.property))
    _ = N * (a / N) + N := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    _ ≤ 2 * a := by
      have := Nat.mul_div_le a N
      change N ≤ a at ha
      omega

/-- Grouping monomials by their coordinate residues preserves a fixed fraction of the rows. -/
private theorem supported_rows (hd : 2 ≤ d) (ha : 300 * d ≤ a)
    (A : Finset (Fin a)) (hA : 300 * A.card ≤ a) (T : Finset (Term a d))
    (hT : Fintype.card (Term (300 * d) d) * l ≤ T.card) :
    ∃ e : Fin (a / 100) ↪ Fin a, (A : Set (Fin a)) ⊆ Set.range e ∧
      ∃ U ⊆ T, l ≤ U.card ∧ ∀ t ∈ U, (t.val : Set (Fin a)) ⊆ Set.range e := by
  let label (t : Term a d) : Term (300 * d) d :=
    ⟨t.val.image (residue hd), Finset.card_image_le.trans t.property⟩
  obtain ⟨b, hb⟩ := exists_large_fiber T label (label_count_pos d) hT
  let B := Finset.univ.filter fun p : Fin a => residue hd p ∈ b.val
  have hAB : (A ∪ B).card ≤ a / 100 := by
    have hB : 300 * B.card ≤ 2 * a := residue_bound hd ha b
    have := Finset.card_union_le A B
    omega
  obtain ⟨C, hC, hcard⟩ := Finset.exists_superset_card_eq hAB
    (by rw [Fintype.card_fin]; exact Nat.div_le_self _ _)
  let e : Fin (a / 100) ↪ Fin a := (C.orderEmbOfFin hcard).toEmbedding
  have he : Set.range e = (C : Set (Fin a)) := C.range_orderEmbOfFin hcard
  refine ⟨e, ?_, T.filter (fun t => label t = b), Finset.filter_subset _ _, hb, ?_⟩
  · rw [he]
    exact fun _ hp => hC (Finset.mem_union_left _ hp)
  · intro t ht
    rw [he]
    intro p hp
    apply hC
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← (Finset.mem_filter.mp ht).2]
    exact Finset.mem_image_of_mem _ hp

private theorem evaluation_rank (d : ℕ) (X : Fin L → V a) :
    spanDim (Set.range (fun t : Term a d => fun i => mon (X i) t.val)) =
      spanDim (Set.range (fun i => values d (X i))) := by
  let M : Matrix (Term a d) (Fin L) F := Matrix.of fun t i => mon (X i) t.val
  exact M.finrank_span_range_row.trans M.finrank_span_range_col.symm

private theorem projected_row (X : Fin L → V a) (e : Fin m ↪ Fin a) (t : Term a d)
    (ht : (t.val : Set (Fin a)) ⊆ Set.range e) :
    (fun i => mon (X i) t.val) ∈
      Set.range (fun s : Term m d => fun i => mon (project e X i) s.val) := by
  have hc : (t.val.preimage e e.injective.injOn).card ≤ d := by
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans t.property
  refine ⟨⟨_, hc⟩, ?_⟩
  funext i
  exact Finset.prod_preimage e t.val e.injective.injOn (X i)
    (fun _ hp hn => (hn (ht hp)).elim)

private theorem independent_projection (hd : 2 ≤ d) (ha : 300 * d ≤ a)
    (A : Finset (Fin a)) (hA : 300 * A.card ≤ a) (X : Fin L → V a)
    (hind : LinearIndependent F (fun i => values d (X i)))
    (hlen : Fintype.card (Term (300 * d) d) * l ≤ L) :
    ∃ e : Fin (a / 100) ↪ Fin a, (A : Set (Fin a)) ⊆ Set.range e ∧
      ∃ I : Finset (Fin L), I.card = l ∧
        LinearIndepOn F (fun i => values d (project e X i)) (I : Set (Fin L)) := by
  let row (t : Term a d) := fun i => mon (X i) t.val
  have hrank : spanDim (Set.range row) = L :=
    (evaluation_rank d X).trans ((finrank_span_eq_card hind).trans (Fintype.card_fin _))
  obtain ⟨T, hcard, hT⟩ := independent_indices row hrank.ge
  obtain ⟨e, he, U, hUT, hU, hsupp⟩ := supported_rows hd ha A hA T (hlen.trans_eq hcard.symm)
  refine ⟨e, he, independent_indices _ ?_⟩
  rw [← evaluation_rank]
  have hrows : LinearIndependent F (fun t : U => row t.val) := hT.mono hUT
  calc
    l ≤ U.card := hU
    _ = spanDim (Set.range (fun t : U => row t.val)) :=
      (Fintype.card_coe U).symm.trans (finrank_span_eq_card hrows).symm
    _ ≤ _ := by
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨t, rfl⟩
      exact projected_row X e t.val (hsupp t.val t.property)

private theorem thin_sublist {E : Type} [AddCommGroup E] [Module F E]
    {v : Fin L → E} (hv : Thin k q v) (f : Fin l ↪ Fin L) : Thin k q (v ∘ f) := by
  intro I
  have hI := hv (I.map f)
  rw [Finset.card_map, Finset.coe_map, ← Set.image_comp] at hI
  exact hI

private theorem products_project (e : Fin m ↪ Fin a) (u : Forms a r h)
    (hu : ∀ i b p, p ∉ Set.range e → u i b p = 0) (x : V a) :
    products (fun i b => u i b ∘ e) (x ∘ e) = products u x := by
  funext w
  unfold products
  apply Finset.prod_congr rfl
  intro i _
  cases w i with
  | none => rfl
  | some b =>
    exact Fintype.sum_of_injective e e.injective _ (fun p => u i b p * x p)
      (fun p hp => by rw [hu i b p hp, zero_mul]) (fun _ => rfl)

private theorem admissible_sublist (hd : 2 ≤ d) (ha : 300 * d ≤ a)
    (hlen : Fintype.card (Term (300 * d) d) * l ≤ L)
    {S : Finset (V a)} {u : Forms a (d - 2) h} (hforms : 100 * ((d - 2) * h) ≤ k)
    (hdisj : DisjointBlocks u) (A : Finset (Fin a)) (hA : 300 * A.card ≤ a)
    (hsupp : ∀ i b p, p ∉ A → u i b p = 0)
    (X : Fin L → V a) (hX : FullList d k q S u X) :
    ∃ I : Finset (Fin L), ∃ hI : I.card = l,
      (∀ i, (X ∘ I.orderEmbOfFin hI) i ∈ S) ∧
      ∃ e : Fin (a / 100) ↪ Fin a,
        Admissible d k q (project e (X ∘ I.orderEmbOfFin hI)) := by
  obtain ⟨e, he, I, hI, hind⟩ := independent_projection hd ha A hA X hX.2.1 hlen
  let f := (I.orderEmbOfFin hI).toEmbedding
  let v : Forms (a / 100) (d - 2) h := fun i b => u i b ∘ e
  refine ⟨I, hI, fun i => hX.1 (f i), e, ?_, h, v, hforms, ?_, ?_⟩
  · apply (linearIndepOn_range_iff f.injective (fun i => values d (project e X i))).mp
    rw [show Set.range f = (I : Set (Fin L)) from I.range_orderEmbOfFin hI]
    exact hind
  · exact fun i j hij b c p => hdisj i j hij b c (e p)
  · have hu : ∀ i b p, p ∉ Set.range e → u i b p = 0 :=
      fun i b p hp => hsupp i b p (fun hpA => hp (he hpA))
    have hprod : (fun i => products v (project e (X ∘ f) i)) =
        (fun j => products u (X j)) ∘ f :=
      funext fun i => products_project e u hu (X (f i))
    exact hprod.symm ▸ thin_sublist hX.2.2 f

private theorem agree_on_positions {α : Type} {X Y : Fin L → α}
    {I J : Finset (Fin L)} {hI : I.card = l} {hJ : J.card = l}
    (hIJ : I = J) (hXY : X ∘ I.orderEmbOfFin hI = Y ∘ J.orderEmbOfFin hJ) :
    Set.EqOn X Y (I : Set (Fin L)) := by
  subst J
  intro i hi
  rw [← I.range_orderEmbOfFin hI] at hi
  obtain ⟨j, rfl⟩ := hi
  exact congrFun hXY j

/-- A sublist, its positions and the remaining entries determine the entire ordered list. -/
private theorem count_sublists {α : Type} [Finite α] (S : Finset α)
    (P : (Fin L → α) → Prop) (Q : (Fin l → α) → Prop)
    (hmem : ∀ X, P X → ∀ i, X i ∈ S)
    (hsel : ∀ X, P X → ∃ I : Finset (Fin L), ∃ hI : I.card = l, Q (X ∘ I.orderEmbOfFin hI)) :
    Nat.card {X // P X} ≤ 2 ^ L * (Nat.card {Y // Q Y} * S.card ^ (L - l)) := by
  choose I hI hQ using fun X : {X // P X} => hsel X.val X.property
  let J (X : {X // P X}) := (I X)ᶜ
  have hJ (X : {X // P X}) : (J X).card = L - l := by
    rw [show J X = (I X)ᶜ from rfl, Finset.card_compl, Fintype.card_fin, hI]
  let encode (X : {X // P X}) :
      Finset (Fin L) × {Y // Q Y} × (Fin (L - l) → S) :=
    (I X, ⟨X.val ∘ (I X).orderEmbOfFin (hI X), hQ X⟩,
      fun j => ⟨X.val ((J X).orderEmbOfFin (hJ X) j), hmem _ X.property _⟩)
  have hinj : Function.Injective encode := by
    intro X Y hXY
    have heq : I X = I Y := congrArg Prod.fst hXY
    have heq' : J X = J Y := congrArg (fun s : Finset (Fin L) => sᶜ) heq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I X
    · apply agree_on_positions (X := X.val) (Y := Y.val) (hI := hI X) (hJ := hI Y) heq _ hi
      exact congrArg (fun z => z.2.1.val) hXY
    · apply agree_on_positions (X := X.val) (Y := Y.val) (hI := hJ X) (hJ := hJ Y) heq' _
        (Finset.mem_compl.mpr hi)
      exact congrArg (fun z => fun j => (z.2.2 j).val) hXY
  refine (Nat.card_le_card_of_injective encode hinj).trans_eq ?_
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Finset (Fin L)), Fintype.card_finset, Fintype.card_fin,
    Nat.card_eq_fintype_card (α := S), Fintype.card_coe]

private theorem sublist_lower_bound {c n : ℕ} (hc : 0 < c) (hl : 1 ≤ l)
    (hk : 6 * c + 2 ≤ k) (hL : L = c * l)
    (hcount : 2 ^ ((k - 2) * L) ≤ 2 * (2 ^ L * (n * (2 ^ k) ^ (L - l)))) :
    2 ^ (k * l / 2) ≤ n := by
  have hlen : l ≤ L := by
    rw [hL]
    exact Nat.le_mul_of_pos_left l hc
  have hlarge : 6 * L + 2 * l ≤ k * l := by
    rw [hL, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hk
  have hbits : 1 + L + k * (L - l) + k * l / 2 ≤ (k - 2) * L := by
    rw [Nat.mul_sub, Nat.sub_mul]
    have := Nat.mul_le_mul_left k hlen
    omega
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ (1 + L + k * (L - l))) _ (Nat.pow_pos (by decide))
  rw [← pow_add]
  refine ((Nat.pow_le_pow_right (by decide) hbits).trans hcount).trans_eq ?_
  rw [pow_add, pow_add, pow_one, pow_mul]
  ac_rfl

/-- Long lists with independent evaluations and the product-rank condition `Thin`
yield many admissible ordered lists after a choice of initial coordinates for each list. -/
theorem selection_of_long (d : ℕ) (hd : 2 ≤ d) (hs : LongSelection d) : Selection d := by
  let c := Fintype.card (Term (300 * d) d)
  have hc : 0 < c := label_count_pos d
  obtain ⟨M, K, hM, _, hlong⟩ := hs c hc
  refine ⟨M, max K (max (300 * d) (6 * c + 2)), hM, ?_⟩
  intro a k q hk hka hak hq hMq S hS hspread
  obtain ⟨hK, hrest⟩ := max_le_iff.mp hk
  obtain ⟨hsize, hcost⟩ := max_le_iff.mp hrest
  obtain ⟨h, u, A, hforms, hdisj, hA, hsupp, hcount⟩ :=
    hlong a k q hK hka hak hq hMq S hS hspread
  have hl : 1 ≤ a * q := Nat.mul_pos (by omega) hq
  apply sublist_lower_bound hc hl hcost rfl
  refine hcount.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← hS]
  exact count_sublists S (FullList d k q S u) _ (fun _ hX => hX.1)
    (admissible_sublist hd (hsize.trans hka) le_rfl hforms hdisj A hA hsupp)

end PolynomialSums
