module

public import ConductorDescent.Statements.CrossingRectangles
import ConductorDescent.Support.Ratios
import ConductorDescent.Support.Base
import ConductorDescent.Boundary.Splitting

/-!
# Counting prime and composite orders in a rectangle
-/

public section

namespace ConductorDescent

open Boundary Finset
open scoped Classical

variable {k a b : ℕ} {S T : Finset ℂ}

private abbrev isPrime (z : ℂ) : Prop := (orderOf z).Prime

private theorem at_most_one (s : CycleBlock id a S) (t : CycleBlock id b T)
    (nd : (ratioList S T).Nodup)
    (h : ∃ z ∈ ratioList S T, z ^ (a * b) ≠ 1) :
    ((ratioList S T).filter isPrime).card ≤ 1 := by
  obtain ⟨z, hz, ne⟩ := h
  rw [← Multiset.toFinset_card_of_nodup (nd.filter _)]
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨xs, px⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨ys, py⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy)
  exact prime_power_unique px py (common_power s t x xs y ys)
    (fun eq => ne ((common_power s t z hz x xs).trans eq))

private theorem disjoint_primes (pa : a.Prime) (pb : b.Prime) (ab : a ≠ b)
    (s : CycleBlock id a S) (t : CycleBlock id b T)
    (sn : ∀ z ∈ S, z ≠ 0) (tn : ∀ z ∈ T, z ≠ 0) (d : Disjoint S T) :
    ((ratioList S T).filter isPrime).card ≤ max S.card T.card := by
  have co := (Nat.coprime_primes pa pb).mpr ab
  by_cases h : ∃ z ∈ ratioList S T, z ^ (a * b) ≠ 1
  · exact (at_most_one s t (rectangle_nodup co s t sn tn) h).trans
      (le_max_of_le_left (card_pos.mpr s.1))
  have side (x : ℂ) (xs : x ∈ S) (y : ℂ) (yt : y ∈ T) (p : isPrime (x / y)) :
      x ^ a = y ^ a ∨ x ^ b = y ^ b := by
    have one : (x / y) ^ (a * b) = 1 := by
      by_contra ne
      exact h ⟨_, ratio_pair.mpr ⟨_, xs, _, yt, rfl⟩, ne⟩
    by_contra! bad
    exact ((composite_ratio pa pb (tn y yt) one).mpr bad).2 p
  rw [ratio_count]
  by_cases ha : ∃ u ∈ S, ∃ v ∈ T, u ^ a = v ^ a
  · obtain ⟨u, us, v, vt, e⟩ := ha
    have sub : ((S ×ˢ T).filter fun w => isPrime (w.1 / w.2)) ⊆ S ×ˢ {v} := by
      rintro ⟨x, y⟩ hw
      obtain ⟨hm, p⟩ := mem_filter.mp hw
      obtain ⟨xs, yt⟩ := mem_product.mp hm
      refine mem_product.mpr ⟨xs, mem_singleton.mpr ?_⟩
      rcases side x xs y yt p with eq | eq
      · exact pin_powers co (tn v vt)
          (eq.symm.trans ((s.2.2 x xs u us).trans e)) (t.2.2 y yt v vt)
      · have ex : x = v := pin_powers co (tn v vt)
          ((s.2.2 x xs u us).trans e) (eq.trans (t.2.2 y yt v vt))
        exact (Finset.disjoint_left.mp d (ex ▸ xs) vt).elim
    exact (card_le_card sub).trans (by simp)
  by_cases hb : ∃ u ∈ S, ∃ v ∈ T, u ^ b = v ^ b
  · obtain ⟨u, us, v, vt, e⟩ := hb
    have sub : ((S ×ˢ T).filter fun w => isPrime (w.1 / w.2)) ⊆ {u} ×ˢ T := by
      rintro ⟨x, y⟩ hw
      obtain ⟨hm, p⟩ := mem_filter.mp hw
      obtain ⟨xs, yt⟩ := mem_product.mp hm
      refine mem_product.mpr ⟨mem_singleton.mpr ?_, yt⟩
      have eq := (side x xs y yt p).resolve_left fun e' => ha ⟨_, xs, _, yt, e'⟩
      exact pin_powers co (sn u us) (s.2.2 x xs u us)
        (eq.trans ((t.2.2 y yt v vt).trans e.symm))
    exact (card_le_card sub).trans (by simp)
  have empty : ((S ×ˢ T).filter fun w => isPrime (w.1 / w.2)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ hw
    obtain ⟨hm, p⟩ := mem_filter.mp hw
    obtain ⟨xs, yt⟩ := mem_product.mp hm
    exact (side x xs y yt p).elim (fun e => ha ⟨_, xs, _, yt, e⟩)
      (fun e => hb ⟨_, xs, _, yt, e⟩)
  simp [empty]

private theorem all_but_axes (pa : a.Prime) (pb : b.Prime) (ab : a ≠ b)
    (s : CycleBlock id a S) (t : CycleBlock id b T) (tn : ∀ z ∈ T, z ≠ 0)
    {z : ℂ} (zs : z ∈ S) (zt : z ∈ T) {x y : ℂ}
    (xs : x ∈ S) (yt : y ∈ T) (dx : x ≠ z) (dy : y ≠ z) :
    compositeOrder (x / y) := by
  have he := diagonal_order pa pb ab (tn z zt) (tn y yt)
    (s.2.2 x xs z zs) (t.2.2 y yt z zt) dx dy
  simp only [id_eq, div_self (tn z zt), div_one] at he
  rw [compositeOrder, he]
  refine ⟨one_lt_mul_of_lt_of_le pa.one_lt pb.one_lt.le, ?_⟩
  exact Nat.not_prime_mul pa.ne_one pb.ne_one

private theorem axes_bound (pa : a.Prime) (pb : b.Prime) (ab : a ≠ b)
    (s : CycleBlock id a S) (t : CycleBlock id b T) (tn : ∀ z ∈ T, z ≠ 0)
    {z : ℂ} (zs : z ∈ S) (zt : z ∈ T) :
    (S.card - 1) * (T.card - 1) ≤ ((ratioList S T).filter compositeOrder).card ∧
      ((ratioList S T).filter isPrime).card ≤ S.card + T.card - 2 := by
  have main := @all_but_axes a b S T pa pb ab s t tn z zs zt
  constructor
  · rw [ratio_count, ← card_erase_of_mem zs, ← card_erase_of_mem zt, ← card_product]
    apply card_le_card
    rintro ⟨x, y⟩ h
    obtain ⟨xs, yt⟩ := mem_product.mp h
    obtain ⟨dx, hx⟩ := mem_erase.mp xs
    obtain ⟨dy, hy⟩ := mem_erase.mp yt
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, main hx hy dx dy⟩
  rw [ratio_count]
  have sub : ((S ×ˢ T).filter fun w => isPrime (w.1 / w.2)) ⊆
      ((S.erase z ×ˢ {z}) ∪ ({z} ×ˢ T.erase z)) := by
    rintro ⟨x, y⟩ h
    obtain ⟨hm, p⟩ := mem_filter.mp h
    obtain ⟨xs, yt⟩ := mem_product.mp hm
    by_cases dx : x = z
    · subst x
      by_cases dy : y = z
      · subst y
        change Nat.Prime (orderOf (z / z)) at p
        simp [div_self (tn z zt)] at p
        exact (Nat.not_prime_one p).elim
      exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _, mem_erase.mpr ⟨dy, yt⟩⟩)
    have dy : y = z := Classical.byContradiction fun ne => (main xs yt dx ne).2 p
    exact mem_union_left _ (mem_product.mpr ⟨mem_erase.mpr ⟨dx, xs⟩, mem_singleton.mpr dy⟩)
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  simp only [card_product, card_erase_of_mem zs, card_erase_of_mem zt, card_singleton,
    Nat.mul_one, Nat.one_mul]
  have := card_pos.mpr (show S.Nonempty from ⟨_, zs⟩)
  have := card_pos.mpr (show T.Nonempty from ⟨_, zt⟩)
  omega

private theorem disjoint_composite (d : Disjoint S T) (s : S.Nonempty) (t : T.Nonempty)
    (hk : 0 < k) (hs : ∀ x ∈ S, x ∈ roots k) (ht : ∀ y ∈ T, y ∈ roots k)
    (bound : ((ratioList S T).filter isPrime).card ≤ max S.card T.card) :
    (S.card - 1) * (T.card - 1) ≤ ((ratioList S T).filter compositeOrder).card := by
  let R := ratioList S T
  have split := congrArg Multiset.card (Multiset.filter_add_not isPrime R)
  have size : R.card = S.card * T.card := by simp [R, ratioList]
  rw [Multiset.card_add, size] at split
  have eq : R.filter (fun z => ¬ isPrime z) = R.filter compositeOrder := by
    apply Multiset.filter_congr
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ratio_pair.mp hz
    have ne : x / y ≠ 1 := fun e => disjoint_left.mp d hx
      (((div_eq_one_iff_eq (letter_ne_zero hk.ne' (ht y hy))).mp e).symm ▸ hy)
    have he : (x / y) ^ k = 1 := by rw [div_pow, hs x hx, ht y hy, div_one]
    exact and_iff_right (nontrivial_order hk he ne) |>.symm
  rw [eq] at split
  have sx := card_pos.mpr s
  have sy := card_pos.mpr t
  have decomp :
      S.card * T.card = (S.card - 1) * (T.card - 1) + (S.card - 1) + (T.card - 1) + 1 := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ S.card from sx),
      ← Nat.sub_add_cancel (show 1 ≤ T.card from sy), add_mul, mul_add]
    simp only [one_mul, mul_one, add_assoc]
  change (R.filter isPrime).card ≤ _ at bound
  change _ ≤ (R.filter compositeOrder).card
  omega

theorem rectangle_orders :
  ∀ k a b : ℕ, 1 < k → Odd k → a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ S T : Finset ℂ, CycleBlock id a S → CycleBlock id b T →
      (∀ z ∈ S, z ∈ roots k) → (∀ z ∈ T, z ∈ roots k) →
      let R := ratioList S T
      let P := (R.filter fun z => (orderOf z).Prime).card
      R.Nodup ∧ (∀ x ∈ R, ∀ y ∈ R, x ^ (a * b) = y ^ (a * b)) ∧
      (S.card - 1) * (T.card - 1) ≤ (R.filter compositeOrder).card ∧
      (2 ≤ S.card → 2 ≤ T.card →
        P ≤ S.card + T.card - 2 ∧ (Disjoint S T → P ≤ max S.card T.card)) ∧
      ((∃ z ∈ R, z ^ (a * b) ≠ 1) → P ≤ 1) := by
  intro k a b hk _ pa pb ab _ _ S T s t hs ht
  have pk : 0 < k := by omega
  have sn : ∀ x ∈ S, x ≠ 0 := fun x hx => letter_ne_zero pk.ne' (hs x hx)
  have tn : ∀ y ∈ T, y ≠ 0 := fun y hy => letter_ne_zero pk.ne' (ht y hy)
  have nd := rectangle_nodup ((Nat.coprime_primes pa pb).mpr ab) s t sn tn
  refine ⟨nd, common_power s t, ?_, ?_, at_most_one s t nd⟩
  · by_cases dis : Disjoint S T
    · exact disjoint_composite dis s.1 t.1 pk hs ht (disjoint_primes pa pb ab s t sn tn dis)
    obtain ⟨z, zs, zt⟩ := not_disjoint_iff.mp dis
    exact (axes_bound pa pb ab s t tn zs zt).1
  intro hm hn
  refine ⟨?_, disjoint_primes pa pb ab s t sn tn⟩
  by_cases dis : Disjoint S T
  · exact (disjoint_primes pa pb ab s t sn tn dis).trans (by omega)
  obtain ⟨z, zs, zt⟩ := not_disjoint_iff.mp dis
  exact (axes_bound pa pb ab s t tn zs zt).2


private theorem not_composite (pa : a.Prime) {x y : ℂ} (ny : y ≠ 0) (h : x ^ a = y ^ a)
    (c : compositeOrder (x / y)) : False := by
  by_cases e : x = y
  · exact c.1.ne' (orderOf_eq_one_iff.mpr ((div_eq_one_iff_eq ny).mpr e))
  exact c.2 ((ratio_order pa ny h e).symm ▸ pa)

private theorem axes_count (pa : a.Prime) (pb : b.Prime) (ab : a ≠ b)
    (s : CycleBlock id a S) (t : CycleBlock id b T) (tn : ∀ z ∈ T, z ≠ 0)
    {z : ℂ} (zs : z ∈ S) (zt : z ∈ T) :
    ((ratioList S T).filter compositeOrder).card = (S.card - 1) * (T.card - 1) := by
  refine le_antisymm ?_ (axes_bound pa pb ab s t tn zs zt).1
  rw [ratio_count, ← card_erase_of_mem zs, ← card_erase_of_mem zt, ← card_product]
  apply card_le_card
  rintro ⟨x, y⟩ h
  obtain ⟨hm, c⟩ := mem_filter.mp h
  obtain ⟨xs, yt⟩ := mem_product.mp hm
  change compositeOrder (x / y) at c
  refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, xs⟩, mem_erase.mpr ⟨?_, yt⟩⟩
  · rintro (eq : x = z)
    subst x
    exact not_composite pb (tn y yt) (t.2.2 z zt y yt) c
  · rintro (eq : y = z)
    subst y
    exact not_composite pa (tn z zt) (s.2.2 x xs z zs) c

private theorem cycle_size {z : ℂ} (p : a.Prime) (h : z ≠ 0) :
    (cycleBag a z).toFinset.card = a := by
  have nd : (cycleBag a z).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective p h) Finset.univ.nodup
  exact (Multiset.toFinset_card_of_nodup nd).trans (card_cycleBag _ _)

theorem sharp_rectangle :
  ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ∀ ξ ∈ roots a, ξ ≠ 1 →
    ∃ S T : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ roots a ∧ z ≠ 1) ∧
      (∀ z, z ∈ T ↔ ∃ w ∈ roots b, z = ξ * w) ∧
      ((ratioList S T).filter compositeOrder).card = (a - 2) * (b - 1) := by
  intro a b pa pb ab ξ hx ne
  have nx := letter_ne_zero pa.ne_zero hx
  let U := (cycleBag a 1).toFinset
  let S := U.erase 1
  let T := (cycleBag b ξ).toFinset
  have memU (x : ℂ) : x ∈ U ↔ x ∈ roots a := by
    unfold U
    rw [Multiset.mem_toFinset]
    exact ⟨fun m => (cycle_power pa m).trans (one_pow _),
      fun he => cycle_mem pa one_ne_zero (he.trans (one_pow a).symm)⟩
  have memT (y : ℂ) : y ∈ T ↔ ∃ w ∈ roots b, y = ξ * w := by
    constructor
    · intro hy
      have e := cycle_power pb (Multiset.mem_toFinset.mp hy)
      refine ⟨y / ξ, ?_, (mul_div_cancel₀ y nx).symm⟩
      change (y / ξ) ^ b = 1
      rw [div_pow, e, div_self (pow_ne_zero _ nx)]
    · rintro ⟨w, hw, rfl⟩
      exact Multiset.mem_toFinset.mpr
        (cycle_mem pb nx (by rw [mul_pow, hw, mul_one]))
  have xs : ξ ∈ S := mem_erase.mpr ⟨ne, (memU ξ).mpr hx⟩
  have xt : ξ ∈ T := Multiset.mem_toFinset.mpr (cycle_mem pb nx rfl)
  refine ⟨S, T, fun x => ?_, memT, ?_⟩
  · simp [S, memU, and_comm]
  have s : CycleBlock id a S := by
    refine ⟨⟨_, xs⟩, Set.injOn_id _, fun x h y g => ?_⟩
    exact ((memU x).mp (mem_erase.mp h).2).trans ((memU y).mp (mem_erase.mp g).2).symm
  have t : CycleBlock id b T := by
    refine ⟨⟨_, xt⟩, Set.injOn_id _, fun x h y g => ?_⟩
    exact (cycle_power pb (Multiset.mem_toFinset.mp h)).trans
      (cycle_power pb (Multiset.mem_toFinset.mp g)).symm
  have tn : ∀ y ∈ T, y ≠ 0 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := (memT y).mp hy
    exact mul_ne_zero nx (letter_ne_zero pb.ne_zero hw)
  have size : S.card = a - 1 := by
    have one : 1 ∈ U := (memU 1).mpr (one_pow a)
    rw [show S = U.erase 1 from rfl, card_erase_of_mem one, cycle_size pa one_ne_zero]
  rw [axes_count pa pb ab s t tn xs xt, size, cycle_size pb nx, Nat.sub_sub]

theorem rectangle_orders_statement : RectangleOrders := rectangle_orders

theorem sharp_rectangle_statement : SharpRectangle := sharp_rectangle

end ConductorDescent
