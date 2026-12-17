module

public import PSDirectionData
import PSRare
import Mathlib.Algebra.Field.ZMod

/-! A simultaneous bound for exceptional directions on all subspaces of a given dimension. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n t d b : ℕ}

/-- If the bound fails, the bad directions span at least `t` dimensions modulo `U`. -/
private theorem bad_direction_list {f : Coeff n (d + 1)} (hf : ¬ GoodDirections t b f) :
    ∃ (U : Submodule F (V n)) (a : Fin t → V n), Module.finrank F U = t ∧
      LinearIndependent F (U.mkQ ∘ a) ∧ ∀ i, BadDirection b f U (a i) := by
  obtain ⟨U, hfail⟩ := not_forall.mp hf
  obtain ⟨hU, hfail⟩ := not_imp.mp hfail
  let S := {a | BadDirection b f U a}
  let W := Submodule.span F (U.mkQ '' S)
  have hrank : t ≤ Module.finrank F W := by
    by_contra! hsmall
    let E := W.comap U.mkQ
    have hUE : U ≤ E := U.le_comap_mkQ W
    have hmap : E.map U.mkQ = W := Submodule.map_comap_eq_of_surjective U.mkQ_surjective W
    have hdim := (U.mkQ.comp E.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp, Submodule.range_subtype, hmap, LinearMap.ker_comp,
      U.ker_mkQ, (Submodule.comapSubtypeEquivOfLe hUE).finrank_eq, hU] at hdim
    refine hfail ⟨E, hUE, by omega, ?_⟩
    intro a ha z p
    apply le_of_not_gt
    intro h
    exact ha (Submodule.subset_span (Set.mem_image_of_mem U.mkQ
      (show a ∈ S from ⟨z, p, h⟩)))
  obtain ⟨w, hw, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq F (U.mkQ '' S)
  have hlift (i : Fin t) : ∃ a ∈ S, U.mkQ a = w (Fin.castLE hrank i) := hw _
  choose a ha heq using hlift
  refine ⟨U, a, hU, ?_, ha⟩
  rw [show U.mkQ ∘ a = w ∘ Fin.castLE hrank from funext heq]
  exact hind.comp _ (Fin.castLE_injective hrank)

/-- A basis of the space and a list of directions together cost at most `2nt` bits. -/
private theorem direction_cover (lists : DirectionListTail) (hd : 1 ≤ d)
    {r q : ℕ} (hrare : Rare (fun g : Coeff t d => BiasedCompletion b g) r)
    (hbits : 2 * (n * t) + q ≤ t * r) :
    Rare (fun f : Coeff n (d + 1) => ¬ GoodDirections t b f) q := by
  let space (u : Fin t → V n) := Submodule.span F (Set.range u)
  let I := {p : (Fin t → V n) × (Fin t → V n) // Module.finrank F (space p.1) = t ∧
    LinearIndependent F ((space p.1).mkQ ∘ p.2)}
  let Q (p : I) (f : Coeff n (d + 1)) := ∀ i, BadDirection b f (space p.val.1) (p.val.2 i)
  refine rare_cover Q (k := t * r) ?_ ?_ ?_
  · intro f hf
    obtain ⟨U, a, hU, hind, hbad⟩ := bad_direction_list hf
    let B := Module.finBasisOfFinrankEq F U hU
    let u := U.subtype ∘ B
    have hspan : space u = U := by
      unfold space u
      rw [Set.range_comp, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]
    refine ⟨⟨(u, a), ?_⟩, ?_⟩
    · change Module.finrank F (space u) = t ∧ LinearIndependent F ((space u).mkQ ∘ a)
      rw [hspan]
      exact ⟨hU, hind⟩
    · simpa only [Q, hspan] using hbad
  · intro p
    exact lists n t d t b r hd hrare _ _ p.property.1 p.property.2
  · refine (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← Finset.card_univ,
      cube_size, ← pow_mul, ← pow_add, ← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) hbits

private theorem direction_budget {C q : ℕ} (hC : 0 < C) (hn : 0 < n)
    (hspace : 4 * C * n ≤ t ^ d) (hq : 4 * C * q ≤ t ^ (d + 1)) :
    2 * (n * t) + q ≤ t * (t ^ d / C) := by
  have hlist : 4 * n ≤ t ^ d / C := by
    rw [Nat.le_div_iff_mul_le hC, Nat.mul_right_comm]
    exact hspace
  have hcost := Nat.mul_le_mul_left t hlist
  rw [Nat.mul_left_comm t, Nat.mul_comm t n] at hcost
  rw [pow_succ'] at hq
  have hround := hq.trans (Nat.mul_le_mul_left t (Nat.lt_mul_div_succ (t ^ d) hC).le)
  rw [Nat.mul_assoc, Nat.mul_left_comm 4, Nat.mul_left_comm t C] at hround
  have hbound := Nat.le_of_mul_le_mul_left hround hC
  rw [Nat.mul_succ] at hbound
  have hnt := Nat.le_mul_of_pos_left t hn
  omega

/-- The completion bound and the fixed-list estimate control all exceptional spaces at once. -/
theorem direction_tail_of_lists :
    DirectionListTail → (∀ d : ℕ, 1 ≤ d → CompletionTail d) → DirectionTail := by
  intro lists completions d hd
  have hd' : 1 ≤ d := by omega
  obtain ⟨C, hC, tail⟩ := completions d hd'
  refine ⟨4 * C, Nat.mul_pos (by decide) hC, ?_⟩
  intro n t b q ht htn hspace hb hq
  have hb' : C * b ≤ t := by
    rw [Nat.mul_assoc] at hb
    omega
  exact direction_cover lists hd' (tail t b (t ^ d / C) hb' (Nat.mul_div_le _ _))
    (direction_budget hC (by omega) hspace hq)

end PolynomialSums
