module

public import PEJointCellsTarget
import Mathlib.FieldTheory.Finiteness

/-! # Cutting a branching program and decomposing the large parts into sums -/

public section
noncomputable section

section

open Classical Module
namespace PolylogExtractors.Cuts.Branch

variable {n k : ℕ}

private theorem intermediate_subspace {P Q : Submodule F (V n)} (hPQ : P ≤ Q)
    (hP : finrank F P ≤ k) (hQ : k ≤ finrank F Q) :
    ∃ K : Submodule F (V n), P ≤ K ∧ K ≤ Q ∧ finrank F K = k := by
  induction k, hP using Nat.le_induction with
  | base => exact ⟨P, le_rfl, hPQ, rfl⟩
  | succ i _ ih =>
    obtain ⟨R, hPR, hRQ, hR⟩ := ih (Nat.le_of_succ_le hQ)
    have hlt : R < Q := lt_of_le_not_ge hRQ fun hQR => by
      have := Submodule.finrank_mono hQR
      omega
    obtain ⟨v, hvQ, hvR⟩ := exists_mem_notMem_of_lt hlt
    refine ⟨R ⊔ Submodule.span F {v}, hPR.trans le_sup_left,
      sup_le hRQ ((Submodule.span_singleton_le_iff_mem v Q).mpr hvQ), ?_⟩
    rw [Submodule.finrank_sup_span_singleton hvR, hR]

/-- The second summand varies in a `k`-space invisible to the past tests.
Its complement is invisible to all future tests. -/
private theorem complementary_directions (hkn : k ≤ n)
    (U W : Submodule F (V n →ₗ[F] F)) (hUW : Disjoint U W)
    (hU : finrank F U ≤ n - k) (hW : finrank F W ≤ k) :
    ∃ L K : Submodule F (V n), L ≤ W.dualCoannihilator ∧ K ≤ U.dualCoannihilator ∧
      IsCompl L K ∧ finrank F K = k := by
  have hsum : Codisjoint U.dualCoannihilator W.dualCoannihilator := by
    rw [codisjoint_iff, ← Subspace.dualCoannihilator_inf, hUW.eq_bot,
      Submodule.dualCoannihilator_bot]
  obtain ⟨P, hPU, hPW⟩ := hsum.exists_isCompl
  have hP : finrank F P ≤ k := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hPW
    have hcodim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    exact (Nat.add_right_cancel (hdim.trans hcodim.symm)).le.trans hW
  have hfree : k ≤ finrank F U.dualCoannihilator := by
    have hdim : finrank F U + finrank F U.dualCoannihilator = finrank F (V n) :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq U
    rw [finrank_pi, Fintype.card_fin] at hdim
    omega
  obtain ⟨K, hPK, hKU, hK⟩ := intermediate_subspace hPU hP hfree
  obtain ⟨L, hLW, hLK⟩ := (hPW.codisjoint.mono_left hPK).symm.exists_isCompl
  exact ⟨L, K, hLW, hKU, hLK, hK⟩

private theorem card_sums_of_isCompl {L K : Submodule F (V n)} (hLK : IsCompl L K)
    {A B : Finset (V n)} (hA : ∀ x ∈ A, x ∈ L) (hB : ∀ y ∈ B, y ∈ K) :
    ((A ×ˢ B).image (fun p => p.1 + p.2)).card = A.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  obtain ⟨hpx, hpy⟩ := Finset.mem_product.mp hp
  obtain ⟨hqx, hqy⟩ := Finset.mem_product.mp hq
  have hpq : (⟨p.1, hA _ hpx⟩, ⟨p.2, hB _ hpy⟩) =
      ((⟨q.1, hA _ hqx⟩, ⟨q.2, hB _ hqy⟩) : L × K) :=
    (L.prodEquivOfIsCompl K hLK).injective heq
  exact congrArg (fun z : L × K => ((z.1 : V n), (z.2 : V n))) hpq

/-- A large part at a stopping edge is a sum of two sets with unique representations.
The output on the part depends only on the second summand. -/
theorem large_part_decomposition {Y : Type} {k₁ : ℕ} (hkn : k ≤ n)
    (U W : Submodule F (V n →ₗ[F] F)) (hUW : Disjoint U W)
    (hU : finrank F U ≤ n - k) (hW : finrank F W ≤ k)
    (M : Finset (V n)) (h : V n → Y) (hlarge : 2^(k₁+k) ≤ M.card)
    (hmem : ∀ x ∈ M, ∀ x' : V n, (∀ u ∈ U, u x = u x') → x' ∈ M)
    (hout : ∀ x ∈ M, ∀ x' ∈ M, (∀ w ∈ W, w x = w x') → h x = h x') :
    ∃ (A B : Finset (V n)) (z : V n → Y),
      2^k₁ ≤ A.card ∧ 2^k ≤ B.card ∧ M = (A ×ˢ B).image (fun p => p.1+p.2) ∧
      M.card = A.card * B.card ∧ ∀ x ∈ A, ∀ y ∈ B, h (x+y) = z y := by
  obtain ⟨L, K, hLW, hKU, hLK, hK⟩ := complementary_directions hkn U W hUW hU hW
  let A := M.filter (· ∈ L)
  let B := (K : Set (V n)).toFinset
  have memA {x : V n} : x ∈ A ↔ x ∈ M ∧ x ∈ L := Finset.mem_filter
  have memB {y : V n} : y ∈ B ↔ y ∈ K := Set.mem_toFinset
  have stable (x y : V n) (hy : y ∈ K) : x + y ∈ M ↔ x ∈ M := by
    have heq (u : V n →ₗ[F] F) (hu : u ∈ U) : u (x + y) = u x := by
      rw [map_add, (Submodule.mem_dualCoannihilator y).mp (hKU hy) u hu, add_zero]
    exact ⟨fun hxy => hmem _ hxy _ heq, fun hx => hmem _ hx _ fun u hu => (heq u hu).symm⟩
  have add_mem {x y : V n} (hx : x ∈ A) (hy : y ∈ B) : x + y ∈ M :=
    (stable x y (memB.mp hy)).mpr (memA.mp hx).1
  have hsum : M = (A ×ˢ B).image (fun p => p.1 + p.2) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, y, hx, hy, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hLK.codisjoint z
      have hxA := memA.mpr ⟨(stable x y hy).mp hz, hx⟩
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, memB.mpr hy⟩, rfl⟩
    · intro hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_product.mp hp).elim add_mem
  have hcard : M.card = A.card * B.card := by
    rw [hsum]
    exact card_sums_of_isCompl hLK (fun _ hx => (memA.mp hx).2) (fun _ hy => memB.mp hy)
  have hB : B.card = 2 ^ k := by
    rw [Set.toFinset_card]
    change Fintype.card K = 2 ^ k
    rw [Module.card_eq_pow_finrank (K := F), hK, ZMod.card]
  have hA : 2 ^ k₁ ≤ A.card := by
    rw [hcard, hB, pow_add] at hlarge
    exact Nat.le_of_mul_le_mul_right hlarge (Nat.pow_pos (by decide))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) hA)
  refine ⟨A, B, fun y => h (a + y), hA, hB.ge, hsum, hcard, ?_⟩
  intro x hx y hy
  apply hout _ (add_mem hx hy) _ (add_mem ha hy)
  intro w hw
  have vanishes {z : V n} (hz : z ∈ A) : w z = 0 :=
    (Submodule.mem_dualCoannihilator z).mp (hLW (memA.mp hz).2) w hw
  rw [map_add, map_add, vanishes hx, vanishes ha]

end PolylogExtractors.Cuts.Branch

end

section

open Classical
namespace PolylogExtractors.Cuts.Branch
namespace Program

open Function Relation

variable {n s : ℕ} {P : Program n s} {u v : Fin s} {a : F} {x y : V n}

theorem Edge.lt (h : P.Edge u v) : u < v := by
  obtain ⟨b, hb⟩ := h
  exact P.forward u b v hb

theorem path_le (h : ReflTransGen P.Edge u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans e.lt.le

theorem ancestors_mono (e : P.Edge u v) : P.ancestors u ⊆ P.ancestors v :=
  fun _ h => ⟨h.1, h.2.tail e⟩

private theorem iterate_internal {z : Fin s ⊕ F} {i : ℕ}
    (hi : (P.step x)^[i] z = .inl u) :
    i ≤ u.val ∧ ∃ r : Fin s, z = .inl r ∧ ReflTransGen P.Edge r u := by
  induction i generalizing u with
  | zero => exact ⟨Nat.zero_le _, u, hi, .refl⟩
  | succ i ih =>
    rw [iterate_succ_apply'] at hi
    cases hz : (P.step x)^[i] z with
    | inr c => rw [hz, step] at hi; contradiction
    | inl w =>
      rw [hz, step] at hi
      obtain ⟨hle, r, hr, hpath⟩ := ih hz
      have e : P.Edge w u := ⟨_, hi⟩
      exact ⟨Nat.lt_of_le_of_lt hle e.lt, r, hr, hpath.tail e⟩

theorem Traverses.reachable (h : P.Traverses u a x) : P.Reachable u := by
  obtain ⟨i, hi⟩ := h.1
  exact (iterate_internal hi).2

variable (P)

/-- Every start vertex reaches its output sink after at most `s` steps. -/
theorem iterate_runFrom (x : V n) (z : Fin s ⊕ F) :
    (P.step x)^[s] z = .inr (P.runFrom x z) := by
  unfold runFrom
  cases hz : (P.step x)^[s] z with
  | inl w => exact absurd (iterate_internal hz).1 (Nat.not_le.mpr w.isLt)
  | inr _ => rfl

theorem runFrom_inr (x : V n) (c : F) : P.runFrom x (.inr c) = c := by
  unfold runFrom
  rw [iterate_fixed (show P.step x (.inr c) = .inr c from rfl)]
  rfl

theorem runFrom_step (x : V n) (z : Fin s ⊕ F) :
    P.runFrom x (P.step x z) = P.runFrom x z := by
  apply Sum.inr.inj (α := Fin s)
  rw [← P.iterate_runFrom, ← iterate_succ_apply, iterate_succ_apply', P.iterate_runFrom]
  rfl

theorem runFrom_inl (x : V n) (u : Fin s) :
    P.runFrom x (.inl u) = P.runFrom x (P.branch u (P.query u x)) :=
  (P.runFrom_step x (.inl u)).symm

variable {P}

theorem Traverses.run_eq (h : P.Traverses u a x) :
    P.run x = P.runFrom x (P.branch u a) := by
  obtain ⟨⟨i, hi⟩, rfl⟩ := h
  have eq : ∀ j : ℕ, P.runFrom x ((P.step x)^[j] P.root) = P.run x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', P.runFrom_step, ih]
  rw [← P.runFrom_inl, ← hi, eq]

private theorem iterate_ancestors {i : ℕ}
    (hi : (P.step x)^[i] P.root = .inl u)
    (heq : ∀ w ∈ P.ancestors u, P.query w x = P.query w y) :
    (P.step y)^[i] P.root = .inl u := by
  induction i generalizing u with
  | zero => exact hi
  | succ i ih =>
    rw [iterate_succ_apply'] at hi ⊢
    cases hz : (P.step x)^[i] P.root with
    | inr c => rw [hz, step] at hi; contradiction
    | inl w =>
      rw [hz, step] at hi
      have e : P.Edge w u := ⟨_, hi⟩
      have hw : w ∈ P.ancestors u := ⟨(iterate_internal hz).2, .single e⟩
      rw [ih hz (fun j hj => heq j (ancestors_mono e hj)), step, ← heq w hw, hi]

/-- A branch is taken on every input that agrees on all queries up to that branch. -/
theorem Traverses.congr (h : P.Traverses u a x)
    (heq : ∀ w ∈ P.ancestors u, P.query w x = P.query w y) : P.Traverses u a y := by
  obtain ⟨i, hi⟩ := h.1
  exact ⟨⟨i, iterate_ancestors hi heq⟩, (heq u ⟨h.reachable, .refl⟩).symm.trans h.2⟩

/-- Agreement on all queries reachable from a vertex fixes the output from there. -/
theorem runFrom_congr (heq : ∀ w ∈ P.descendants u, P.query w x = P.query w y) :
    P.runFrom x (.inl u) = P.runFrom y (.inl u) := by
  have eq : ∀ i : ℕ, (P.step x)^[i] (.inl u) = (P.step y)^[i] (.inl u) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      cases hz : (P.step x)^[i] (.inl u) with
      | inr _ => rfl
      | inl w =>
        obtain ⟨r, hr, hw⟩ := (iterate_internal hz).2
        cases hr
        rw [step, step, heq w hw]
  unfold runFrom
  rw [eq s]

end Program
end PolylogExtractors.Cuts.Branch

end

section

open Classical
namespace PolylogExtractors.Cuts.Branch
namespace Program

open Function

variable {n s : ℕ} (P : Program n s) (early : Fin s → Prop)

/-- A branch from an early vertex to a sink or to a vertex outside the early set. -/
@[expose] def Crosses (e : Fin s × F) : Prop :=
  early e.1 ∧ ∀ v : Fin s, P.branch e.1 e.2 = .inl v → ¬ early v

/-- The inputs that cross the cut on the specified branch. -/
@[expose] def cutPart (e : Fin s × F) : Finset (V n) :=
  Finset.univ.filter fun x => P.Crosses early e ∧ P.Traverses e.1 e.2 x

variable {P early} {r : Fin s}

theorem mem_cutPart {e : Fin s × F} {x : V n} :
    x ∈ P.cutPart early e ↔ P.Crosses early e ∧ P.Traverses e.1 e.2 x :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem last_early (p : ℕ → Prop) (first : p 0) (last : ∃ j, ¬ p j)
    (back : ∀ i, p (i + 1) → p i) : ∃! i, p i ∧ ¬ p (i + 1) := by
  have mono : ∀ {i j}, i ≤ j → p j → p i := by
    intro i j hij
    induction hij with
    | refl => exact id
    | step _ ih => exact fun h => ih (back _ h)
  have hs := Nat.find_spec last
  cases hm : Nat.find last with
  | zero => exact False.elim (hs (hm.symm ▸ first))
  | succ i =>
    rw [hm] at hs
    have hi : p i := not_not.mp (Nat.find_min last (hm.symm ▸ Nat.lt_succ_self i))
    refine ⟨i, ⟨hi, hs⟩, ?_⟩
    intro j hj
    exact le_antisymm (le_of_not_gt fun h => hs (mono h hj.1))
      (le_of_not_gt fun h => hj.2 (mono h hi))

/-- If the root is early and the early set is closed under predecessors, each
input takes exactly one branch out of the early set. -/
theorem existsUnique_cutPart (hr : P.root = .inl r) (first : early r)
    (back : ∀ u v, P.Edge u v → early v → early u) (x : V n) :
    ∃! e, x ∈ P.cutPart early e := by
  let p := fun i : ℕ => ∃ u : Fin s, (P.step x)^[i] P.root = .inl u ∧ early u
  have ends : ¬ p s := by
    rintro ⟨w, hw, _⟩
    rw [P.iterate_runFrom] at hw
    contradiction
  have pred : ∀ i, p (i + 1) → p i := by
    rintro i ⟨v, hv, hev⟩
    rw [iterate_succ_apply'] at hv
    cases h : (P.step x)^[i] P.root with
    | inr c => rw [h, step] at hv; contradiction
    | inl u =>
      rw [h, step] at hv
      exact ⟨u, h, back u v ⟨_, hv⟩ hev⟩
  obtain ⟨i, ⟨⟨u, hu, heu⟩, hn⟩, unique⟩ :=
    last_early p ⟨r, hr, first⟩ ⟨s, ends⟩ pred
  refine ⟨(u, P.query u x), mem_cutPart.mpr ⟨⟨heu, ?_⟩, ⟨i, hu⟩, rfl⟩, ?_⟩
  · intro v hv hev
    apply hn
    exact ⟨v, by rw [iterate_succ_apply', hu, step, hv], hev⟩
  · rintro ⟨w, a⟩ hw
    obtain ⟨⟨hew, out⟩, ⟨j, hj⟩, ha⟩ := mem_cutPart.mp hw
    have hji : j = i := by
      refine unique j ⟨⟨w, hj, hew⟩, ?_⟩
      rintro ⟨v, hv, hev⟩
      rw [iterate_succ_apply', hj, step, ha] at hv
      exact out v hv hev
    subst j
    have hwu : w = u := Sum.inl.inj (hj.symm.trans hu)
    subst w
    exact Prod.ext rfl ha.symm

/-- Summation over a cut counts each input exactly once, including when the two
answers at a vertex have the same child. -/
theorem sum_cutPart (hr : P.root = .inl r) (first : early r)
    (back : ∀ u v, P.Edge u v → early v → early u)
    {M : Type*} [AddCommMonoid M] (f : V n → M) :
    ∑ e, ∑ x ∈ P.cutPart early e, f x = ∑ x, f x := by
  simp only [cutPart, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨e, he, huniq⟩ := existsUnique_cutPart hr first back x
  rw [Fintype.sum_eq_single e, ite_eq_left (mem_cutPart.mp he)]
  intro e' hne
  exact ite_eq_right fun h => hne (huniq e' (mem_cutPart.mpr h))

open Module

/-- The future span only shrinks along an edge. -/
theorem above_back (P : Program n s) (k : ℕ) (u v : Fin s) (e : P.Edge u v) :
    P.above k v → P.above k u := by
  have h : P.future v ≤ P.future u := Submodule.span_mono
    (Set.image_mono (fun _ h => Relation.ReflTransGen.head e h))
  exact fun h' => lt_of_lt_of_le h' (Submodule.finrank_mono h)

variable {k : ℕ}

theorem unique_entry (P : Program n s) (k : ℕ) (x : V n) : ∃! b, P.enters k x b := by
  by_cases h : P.startsAbove k
  · obtain ⟨w,hw,hw'⟩ := h
    obtain ⟨e,he,uniq⟩ := existsUnique_cutPart hw hw' (P.above_back k) x
    obtain ⟨⟨he₁,he₂⟩,he₃⟩ := mem_cutPart.mp he
    refine ⟨some e,⟨⟨w,hw,hw'⟩,he₁,he₂,he₃⟩,?_⟩
    rintro (_|e') ht
    · exact False.elim (ht ⟨w,hw,hw'⟩)
    · obtain ⟨_,a,b,c⟩ := ht
      exact congrArg some (uniq e' (mem_cutPart.mpr ⟨⟨a,b⟩,c⟩))
  · refine ⟨none,h,?_⟩
    rintro (_|e) ht
    · rfl
    · exact False.elim (h ht.1)

theorem view_eq {x : V n} {e : Entry s} (he : P.enters k x e) :
    P.view k x = (e,P.answers (P.head e) x,P.run x) := by
  have h := P.unique_entry k x
  have hw : Classical.epsilon (P.enters k x) = e :=
    h.unique (Classical.epsilon_spec h.exists) he
  simp only [view,hw]

end Program
end PolylogExtractors.Cuts.Branch

end
