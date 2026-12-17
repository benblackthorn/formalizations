module

public import PSAdaptive
import PSProgramsProofsBasic
import PSRare

/-! Counting inputs at the cut with a prescribed number of unread coordinates. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n s t : ℕ} {S T : Finset (Fin n)} {a x y : V n} {u : V n → F}

private theorem mem_cube_iff : x ∈ inputCube T a ↔ ∀ j ∉ T, x j = a j := by
  simp only [inputCube, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem cube_subset (hst : S ⊆ T) (hx : x ∈ inputCube T a) :
    inputCube S x ⊆ inputCube T a := by
  intro y hy
  exact mem_cube_iff.mpr fun j hj =>
    (mem_cube_iff.mp hy j (fun h => hj (hst h))).trans (mem_cube_iff.mp hx j hj)

private theorem cube_flip {j : Fin n} (hj : j ∈ S) (hx : x ∈ inputCube S a) :
    x + Pi.single j 1 ∈ inputCube S a := by
  refine mem_cube_iff.mpr fun k hk => ?_
  have hne : k ≠ j := fun e => hk (e ▸ hj)
  rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero, mem_cube_iff.mp hx k hk]

private theorem cube_card (T : Finset (Fin n)) (a : V n) :
    (inputCube T a).card = 2 ^ T.card := by
  have hcard : (Finset.univ : Finset (T → F)).card = 2 ^ T.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card]
  rw [← hcard]
  apply Finset.card_bij (fun x _ (j : T) => x j.val)
  · exact fun _ _ => Finset.mem_univ _
  · intro x hx y hy h
    funext j
    by_cases hj : j ∈ T
    · exact congrFun h ⟨j, hj⟩
    · exact (mem_cube_iff.mp hx j hj).trans (mem_cube_iff.mp hy j hj).symm
  · intro b _
    refine ⟨fun j => if hj : j ∈ T then b ⟨j, hj⟩ else a j, ?_, ?_⟩
    · exact mem_cube_iff.mpr fun j hj => dite_eq_right hj
    · exact funext fun j => dite_eq_left j.property

private theorem cube_not_constant (ht : 1 ≤ t) (hd : SuffixDependence t u)
    (hT : t ≤ T.card) (a : V n) (c : F) :
    ¬ ∀ x ∈ inputCube T a, u x = c := by
  intro h
  obtain ⟨S, hst, hs⟩ := Finset.exists_subset_card_eq hT
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x, hx, hne⟩ := hd S hs a j hj
  have sub : inputCube S a ⊆ inputCube T a :=
    cube_subset hst (mem_cube_iff.mpr fun _ _ => rfl)
  exact hne ((h _ (sub (cube_flip hj hx))).trans (h _ (sub hx)).symm)

variable {P : Program n s} {i : Fin s → Fin n} {v : Fin s}

private theorem runFrom_agree (hq : ∀ v, P.query v = LinearMap.proj (i v))
    (h : ∀ w ∈ P.descendants v, x (i w) = y (i w)) :
    P.runFrom x (.inl v) = P.runFrom y (.inl v) := by
  apply Program.runFrom_congr
  intro w hw
  rw [hq]
  exact h w hw

/-- A reachable vertex computes the restriction to a cube and can query only free bits. -/
private structure OnCube (P : Program n s) (i : Fin s → Fin n) (u : V n → F)
    (T : Finset (Fin n)) (a : V n) (v : Fin s) : Prop where
  reachable : P.Reachable v
  unread : ∀ w ∈ P.descendants v, i w ∈ T
  computes : ∀ x ∈ inputCube T a, P.runFrom x (.inl v) = u x

private theorem OnCube.free (h : OnCube P i u T a v) : i v ∈ T :=
  h.unread v Relation.ReflTransGen.refl

private theorem internal_of_cube (ht : 1 ≤ t) (hd : SuffixDependence t u)
    (hT : t ≤ T.card) {q : Fin s ⊕ F}
    (he : ∀ x ∈ inputCube T a, P.runFrom x q = u x) : ∃ v, q = .inl v := by
  cases q with
  | inl w => exact ⟨w, rfl⟩
  | inr c =>
    exact False.elim (cube_not_constant ht hd hT a c fun x hx =>
      (he x hx).symm.trans (P.runFrom_inr x c))

variable (hq : ∀ w, P.query w = LinearMap.proj (i w))
    (hdis : ∀ v w, P.Edge v w → Disjoint (i '' P.ancestors v) (i '' P.descendants w))
    (ht : 1 ≤ t) (hd : SuffixDependence t u)

include hq hdis ht hd in
private theorem OnCube.child (h : OnCube P i u T a v) (hT : t < T.card)
    (hx : x ∈ inputCube T a) : ∃ w, OnCube P i u (T.erase (i v)) x w := by
  have he : ∀ y ∈ inputCube (T.erase (i v)) x,
      P.runFrom y (P.branch v (x (i v))) = u y := by
    intro y hy
    have hv := h.computes y (cube_subset (Finset.erase_subset _ _) hx hy)
    rw [← P.runFrom_step, Program.step, hq, LinearMap.proj_apply,
      mem_cube_iff.mp hy _ (Finset.notMem_erase _ _)] at hv
    exact hv
  have hsize : t ≤ (T.erase (i v)).card := by
    rw [Finset.card_erase_of_mem h.free]
    omega
  obtain ⟨w, hw⟩ := internal_of_cube ht hd hsize he
  rw [hw] at he
  have hedge : P.Edge v w := ⟨_, hw⟩
  refine ⟨w, ?_, ?_, he⟩
  · obtain ⟨r, hr, path⟩ := h.reachable
    exact ⟨r, hr, path.tail hedge⟩
  · intro z hz
    refine Finset.mem_erase.mpr ⟨?_, h.unread z (Relation.ReflTransGen.head hedge hz)⟩
    intro eq
    have hv : i v ∈ i '' P.ancestors v :=
      ⟨v, ⟨h.reachable, Relation.ReflTransGen.refl⟩, rfl⟩
    exact Set.disjoint_left.mp (hdis v w hedge) hv ⟨z, hz, eq⟩

include hq hdis ht hd in
private theorem OnCube.cut (h : OnCube P i u T x v) (hT : t ≤ T.card) :
    ∃ S ⊆ T, S.card = t ∧ ∃ w, OnCube P i u S x w := by
  induction T using Finset.strongInductionOn generalizing v with
  | _ T ih =>
    rcases hT.eq_or_lt with heq | hlt
    · exact ⟨T, Finset.Subset.refl _, heq.symm, v, h⟩
    · obtain ⟨w, hw⟩ := h.child hq hdis ht hd hlt (mem_cube_iff.mpr fun _ _ => rfl)
      have hsize : t ≤ (T.erase (i v)).card := by
        rw [Finset.card_erase_of_mem h.free]
        omega
      obtain ⟨S, hS, hs, rest⟩ := ih _ (Finset.erase_ssubset h.free) hw hsize
      exact ⟨S, Finset.Subset.trans hS (Finset.erase_subset _ _), hs, rest⟩

include hq hd in
private theorem OnCube.same_suffix (h : OnCube P i u S x v) (k : OnCube P i u T y v)
    (hs : S.card = t) (hT : T.card = t) : S = T := by
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq (hT.trans hs.symm))
  intro j hj
  by_contra hout
  obtain ⟨b, hb, hne⟩ := hd S hs x j hj
  apply hne
  rw [← h.computes _ (cube_flip hj hb), ← h.computes _ hb]
  apply runFrom_agree hq
  intro w hw
  have hne' : i w ≠ j := fun he => hout (he ▸ k.unread w hw)
  rw [Pi.add_apply, Pi.single_eq_of_ne hne', add_zero]

include hq in
private theorem OnCube.collision (h : OnCube P i u S x v) (k : OnCube P i u S y v) :
    ∃ z ∈ collisionShifts u S x, y ∈ inputCube S (x + z) := by
  let z : V n := fun j => if j ∈ S then 0 else y j - x j
  have hz (j) (hj : j ∈ S) : z j = 0 := ite_eq_left hj
  have hz' (j) (hj : j ∉ S) : x j + z j = y j := by
    simp only [z, ite_eq_right hj, add_sub_cancel]
  refine ⟨z, ?_, mem_cube_iff.mpr fun j hj => (hz' j hj).symm⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, ?_⟩
  intro b hb
  have hby : b + z ∈ inputCube S y := by
    refine mem_cube_iff.mpr fun j hj => ?_
    rw [Pi.add_apply, mem_cube_iff.mp hb j hj, hz' j hj]
  rw [← k.computes _ hby, ← h.computes _ hb]
  apply runFrom_agree hq
  intro w hw
  rw [Pi.add_apply, hz _ (h.unread w hw), add_zero]

/-- Inputs whose residual is computed at v and shared by at most 32 prefixes. -/
private def cutInputs (P : Program n s) (i : Fin s → Fin n) (u : V n → F) (t : ℕ)
    (v : Fin s) : Finset (V n) :=
  Finset.univ.filter fun x => ∃ S : Finset (Fin n),
    S.card = t ∧ OnCube P i u S x v ∧ (collisionShifts u S x).card ≤ 32

include hq hd in
private theorem cutInputs_card (v : Fin s) : (cutInputs P i u t v).card ≤ 32 * 2 ^ t := by
  rcases (cutInputs P i u t v).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨S, hs, h, hsmall⟩ := (Finset.mem_filter.mp hx).2
  let cubes := fun z : V n => inputCube S (x + z)
  have sub : cutInputs P i u t v ⊆ (collisionShifts u S x).biUnion cubes := by
    intro y hy
    obtain ⟨T, hT, k, _⟩ := (Finset.mem_filter.mp hy).2
    have heq := h.same_suffix hq hd k hs hT
    subst T
    exact Finset.mem_biUnion.mpr (h.collision hq k)
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (collisionShifts u S x).card * 2 ^ t := by
      apply Finset.card_biUnion_le_card_mul
      intro z _
      exact le_of_eq ((cube_card S (x + z)).trans (congrArg (2 ^ ·) hs))
    _ ≤ _ := Nat.mul_le_mul_right _ hsmall

private theorem split_cube (A : Finset (V n)) {j : Fin n} (hj : j ∈ T)
    (h : ∀ x ∈ inputCube T a,
      2 ^ (T.erase j).card ≤ 2 * (inputCube (T.erase j) x ∩ A).card) :
    2 ^ T.card ≤ 2 * (inputCube T a ∩ A).card := by
  let half (b : F) := inputCube (T.erase j) (Function.update a j b) ∩ A
  have inside (b : F) : Function.update a j b ∈ inputCube T a := by
    refine mem_cube_iff.mpr fun k hk => ?_
    exact Function.update_of_ne (fun he : k = j => hk (he ▸ hj)) b a
  have lower (b : F) : 2 ^ (T.erase j).card ≤ 2 * (half b).card := h _ (inside b)
  have part (b : F) : half b ⊆ inputCube T a ∩ A :=
    Finset.inter_subset_inter (cube_subset (Finset.erase_subset _ _) (inside b))
      (Finset.Subset.refl _)
  have bit (b : F) (x : V n) (hx : x ∈ half b) : x j = b := by
    rw [mem_cube_iff.mp (Finset.mem_inter.mp hx).1 _ (Finset.notMem_erase _ _),
      Function.update_self]
  have hdj : Disjoint (half 0) (half 1) :=
    Finset.disjoint_left.mpr fun {x} hx hy => zero_ne_one ((bit 0 x hx).symm.trans (bit 1 x hy))
  have hsum := Finset.card_le_card (Finset.union_subset (part 0) (part 1))
  rw [Finset.card_union_of_disjoint hdj] at hsum
  rw [← Finset.card_erase_add_one hj, pow_succ]
  have h₀ := lower 0
  have h₁ := lower 1
  omega

variable (hb : BadPrefixBound t u)

include hq hdis ht hd hb in
private theorem OnCube.early (h : OnCube P i u T a v) (hT : T.card = 8 * t) :
    2 ^ T.card ≤ 2 * (inputCube T a ∩ Finset.univ.biUnion (cutInputs P i u t)).card := by
  let bad (x : V n) := ∃ S ⊆ T, S.card = t ∧ 32 < (collisionShifts u S x).card
  have hbad : 2 * ((inputCube T a).filter bad).card ≤ 2 ^ (8 * t) := hb T hT a
  have sub : (inputCube T a).filter (fun x => ¬ bad x) ⊆
      inputCube T a ∩ Finset.univ.biUnion (cutInputs P i u t) := by
    intro x hx
    obtain ⟨hxa, hgood⟩ := Finset.mem_filter.mp hx
    have hxv : OnCube P i u T x v :=
      ⟨h.reachable, h.unread, fun b hb' =>
        h.computes b (cube_subset (Finset.Subset.refl _) hxa hb')⟩
    obtain ⟨S, hst, hs, w, hw⟩ := hxv.cut hq hdis ht hd (by omega)
    have hsmall : (collisionShifts u S x).card ≤ 32 :=
      le_of_not_gt fun hbig => hgood ⟨S, hst, hs, hbig⟩
    refine Finset.mem_inter.mpr ⟨hxa, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hs, hw, hsmall⟩
  have hgood := Finset.card_le_card sub
  have htotal := Finset.card_filter_add_card_filter_not (s := inputCube T a) bad
  rw [cube_card, hT] at htotal
  rw [hT]
  omega

include hq hdis ht hd hb in
private theorem OnCube.cover (h : OnCube P i u T a v) (hT : 8 * t ≤ T.card) :
    2 ^ T.card ≤ 2 * (inputCube T a ∩ Finset.univ.biUnion (cutInputs P i u t)).card := by
  induction T using Finset.strongInductionOn generalizing a v with
  | _ T ih =>
    rcases hT.eq_or_lt with heq | hlt
    · exact h.early hq hdis ht hd hb heq.symm
    · apply split_cube _ h.free
      intro x hx
      obtain ⟨w, hw⟩ := h.child hq hdis ht hd (by omega) hx
      apply ih _ (Finset.erase_ssubset h.free) hw
      rw [Finset.card_erase_of_mem h.free]
      omega

/-- At the cut with `t` unread bits, at least half the inputs lie on cubes with
at most 32 matching prefixes per residual. Each such vertex accounts for at most
`32 * 2 ^ t` inputs. -/
theorem adaptive_program_count : AdaptiveProgramCount := by
  intro n t u ht hn hd hb s P hcoord he
  obtain ⟨i, hq, hdis⟩ := hcoord
  let T : Finset (Fin n) := Finset.univ
  have hT : T.card = n := Fintype.card_fin n
  have hr : ∀ x ∈ inputCube T 0, P.runFrom x P.root = u x := fun x _ => congrFun he x
  obtain ⟨v, hv⟩ := internal_of_cube ht hd (by omega) hr
  rw [hv] at hr
  have h : OnCube P i u T 0 v :=
    ⟨⟨v, hv, Relation.ReflTransGen.refl⟩, fun _ _ => Finset.mem_univ _, hr⟩
  have hcov := h.cover hq hdis ht hd hb (by omega)
  rw [hT] at hcov
  have hcount := Finset.card_biUnion_le_card_mul Finset.univ (cutInputs P i u t)
    (32 * 2 ^ t) (fun w _ => cutInputs_card hq hd w)
  rw [Finset.card_univ, Fintype.card_fin] at hcount
  calc
    2 ^ n ≤ _ := hcov
    _ ≤ 2 * (s * (32 * 2 ^ t)) := Nat.mul_le_mul_left _
      ((Finset.card_le_card Finset.inter_subset_right).trans hcount)
    _ = s * 2 ^ (t + 6) := by
      rw [pow_add, show (2 : ℕ) ^ 6 = 2 * 32 from rfl]
      ac_rfl

/-- With `t = G + d`, the uniform restriction estimates give the coordinate
program lower bound with additive loss `d + 6`. -/
theorem coordinate_lower_of_restrictions (ht : TypicalAdaptiveRestrictions)
    (hp : AdaptivePrefixCount) : CoordinateProgramLower := by
  intro d hd
  obtain ⟨N, hN⟩ := ht d hd
  refine ⟨N, ?_⟩
  intro n hn G hlo hhi
  obtain ⟨hsize, hrare⟩ := hN n hn G hlo hhi
  refine rare_of_imp hrare ?_ le_rfl
  rintro f ⟨s, P, hcoord, he, hsmall⟩ hgood
  have hmass := hp n (G + d) (eval f) (by omega) hgood.2
  have hcount := adaptive_program_count n (G + d) (eval f) (by omega) hsize
    hgood.1 hmass s P hcoord he
  exact (not_lt_of_ge hcount) hsmall

end PolynomialSums
