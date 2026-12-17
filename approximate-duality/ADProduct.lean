module

public import ADMixLower

/-! # Products multiply the minimum `M_s`

For a list of laws `X₁, …, X_k` on `G` and real `s ≥ 0`, put
`M_s = min_{B ≤ G} {log |B| + s ∑ᵢ H₂(q_B Xᵢ)}`. The proof of Theorem 1.5 (`thm:rate`) uses
that the list of product laws `Xᵢ^{⊗N}` on `G^N` has minimum exactly `N M_s`.

We first prove additivity for a list of independent pairs on `G × H`. Product subgroups
give one inequality. For the other, an arbitrary subgroup `B ≤ G × H` has projection `P` to
`G` and kernel part `K = {h | (0, h) ∈ B}` with `|B| = |P| |K|`. A difference of pairs lies in
`B` only if its first coordinate lies in `P` and its second coordinate lies in a fixed coset
of `K`, and by Cauchy–Schwarz on the quotient that coset is at most as likely as `K` itself.
The statement for `G^N` follows by induction, splitting off the first coordinate. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

variable {G H : Type} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]

/-! ### Collisions in a shifted coset -/

/-- The coset mass depends only on the coset. -/
theorem cosetMass_add_mem (r : Law G) (B : AddSubgroup G) (x : G) {b : G} (hb : b ∈ B) :
    cosetMass r B (x + b) = cosetMass r B x := by
  unfold cosetMass
  refine Finset.sum_congr rfl fun z _ => if_congr ?_ rfl rfl
  rw [show z - (x + b) = (z - x) + -b by abel, B.add_mem_cancel_right (B.neg_mem hb)]

/-- Integrating a coset-invariant function against the coset masses. -/
theorem sum_invariant_mass (r : Law G) (B : AddSubgroup G) (g : G → ℝ)
    (hg : ∀ x b, b ∈ B → g (x + b) = g x) :
    ∑ x, cosetMass r B x * g x = (Nat.card B : ℝ) * ∑ z, r.mass z * g z := by
  unfold cosetMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hterm : ∀ x, (if z - x ∈ B then r.mass z else 0) * g x =
      r.mass z * g z * (if z - x ∈ B then 1 else 0) := by
    intro x
    split_ifs with h
    · have hx := hg x (z - x) h
      rw [show x + (z - x) = z by abel] at hx
      rw [hx]
      ring
    · ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, natCard_eq_sum_mem,
    Fintype.sum_equiv (Equiv.subLeft z) (fun x => if z - x ∈ B then (1 : ℝ) else 0)
      (fun b => if b ∈ B then (1 : ℝ) else 0) fun _ => rfl]
  ring

/-- A collision modulo `B` is likeliest in the zero coset: by Cauchy–Schwarz on the quotient,
shifting the target coset by `c` does not increase the probability. -/
theorem collisionMass_shift_le (r : Law G) (B : AddSubgroup G) (c : G) :
    ∑ x, r.mass x * cosetMass r B (x + c) ≤ ∑ x, r.mass x * cosetMass r B x := by
  have hcard : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  have h1 : ∑ x, cosetMass r B x * cosetMass r B (x + c) =
      (Nat.card B : ℝ) * ∑ z, r.mass z * cosetMass r B (z + c) :=
    sum_invariant_mass r B (fun x => cosetMass r B (x + c)) fun x b hb => by
      rw [show x + b + c = x + c + b by abel]
      exact cosetMass_add_mem r B _ hb
  have h2 : ∑ x, cosetMass r B x * cosetMass r B x =
      (Nat.card B : ℝ) * ∑ z, r.mass z * cosetMass r B z :=
    sum_invariant_mass r B (cosetMass r B) fun x _ hb => cosetMass_add_mem r B x hb
  have h3 := sum_mul_translate_le (cosetMass r B) c
  simp only [sq] at h3
  rw [h1, h2] at h3
  exact le_of_mul_le_mul_left h3 hcard

/-! ### Independent pairs -/

/-- The law of an independent pair. -/
def pairLaw (p : Law G) (r : Law H) : Law (G × H) where
  mass x := p.mass x.1 * r.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (r.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, r.total, mul_one, p.total]

omit [AddCommGroup G] [AddCommGroup H] in
/-- The mass function of `pairLaw`. -/
@[simp] theorem pairLaw_mass (p : Law G) (r : Law H) (x : G × H) :
    (pairLaw p r).mass x = p.mass x.1 * r.mass x.2 := by
  rfl

/-- The order of a product subgroup. -/
theorem natCard_prod (B : AddSubgroup G) (K : AddSubgroup H) :
    (Nat.card (B.prod K) : ℝ) = Nat.card B * Nat.card K := by
  rw [natCard_eq_sum_mem (B.prod K), natCard_eq_sum_mem B, natCard_eq_sum_mem K,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [AddSubgroup.mem_prod, ite_zero_mul_ite_zero, mul_one]

/-- The log size of a product subgroup is the sum of the log sizes. -/
theorem logSize_prod (B : AddSubgroup G) (K : AddSubgroup H) :
    logSize (B.prod K) = logSize B + logSize K := by
  have hB : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  have hK : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  simp only [logSize]
  rw [natCard_prod, bits_mul_pos hB hK]

/-- The coset masses of an independent pair at a product subgroup factor. -/
theorem cosetMass_pairLaw_prod (p : Law G) (r : Law H) (B : AddSubgroup G)
    (K : AddSubgroup H) (x : G × H) :
    cosetMass (pairLaw p r) (B.prod K) x = cosetMass p B x.1 * cosetMass r K x.2 := by
  simp only [cosetMass, Finset.sum_mul_sum, Fintype.sum_prod_type, ite_zero_mul_ite_zero,
    AddSubgroup.mem_prod, Prod.fst_sub, Prod.snd_sub, pairLaw_mass]

/-- The quotient collision entropy of an independent pair at a product subgroup is the sum
of the quotient collision entropies. -/
theorem collision_pairLaw_prod (p : Law G) (r : Law H) (B : AddSubgroup G)
    (K : AddSubgroup H) :
    collision (pairLaw p r) (B.prod K) = collision p B + collision r K := by
  have hmass : ∑ x, (pairLaw p r).mass x * cosetMass (pairLaw p r) (B.prod K) x =
      (∑ x, p.mass x * cosetMass p B x) * ∑ y, r.mass y * cosetMass r K y := by
    simp only [cosetMass_pairLaw_prod, pairLaw_mass, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [collision]
  rw [hmass, bits_mul_pos (collisionMass_pos p B) (collisionMass_pos r K)]
  ring

omit [Fintype G] [Fintype H] in
/-- Membership in the projection of a subgroup of `G × H` to `G`. -/
private theorem mem_map_fst {B : AddSubgroup (G × H)} {g : G} :
    g ∈ B.map (AddMonoidHom.fst G H) ↔ ∃ h, (g, h) ∈ B := by
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨b, hab⟩
  · rintro ⟨h, hh⟩
    exact ⟨(g, h), hh, rfl⟩

omit [Fintype G] [Fintype H] in
/-- Membership in the kernel part of a subgroup of `G × H`. -/
private theorem mem_comap_inr {B : AddSubgroup (G × H)} {h : H} :
    h ∈ B.comap (AddMonoidHom.inr G H) ↔ ((0 : G), h) ∈ B := by
  rw [AddSubgroup.mem_comap, AddMonoidHom.inr_apply]

omit [Fintype G] [Fintype H] in
/-- Each fibre of a subgroup of `G × H` over its projection is a coset of its kernel part. -/
private theorem pair_mem_iff {B : AddSubgroup (G × H)} {g : G} {h₀ h : H} (h₀B : (g, h₀) ∈ B) :
    (g, h) ∈ B ↔ h - h₀ ∈ B.comap (AddMonoidHom.inr G H) := by
  rw [mem_comap_inr]
  constructor
  · intro hh
    simpa using B.sub_mem hh h₀B
  · intro hh
    simpa using B.add_mem hh h₀B

/-- The order of a subgroup of `G × H` is the order of its projection to `G` times the order
of its kernel part. -/
theorem natCard_eq_map_fst_mul (B : AddSubgroup (G × H)) :
    (Nat.card B : ℝ) =
      Nat.card (B.map (AddMonoidHom.fst G H)) * Nat.card (B.comap (AddMonoidHom.inr G H)) := by
  rw [natCard_eq_sum_mem B, natCard_eq_sum_mem (B.map (AddMonoidHom.fst G H)),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ B.map (AddMonoidHom.fst G H)
  · obtain ⟨h₀, hh₀⟩ := mem_map_fst.mp hg
    rw [ite_eq_left hg, one_mul, natCard_eq_sum_mem]
    exact Fintype.sum_equiv (Equiv.subRight h₀) _ _ fun h => if_congr (pair_mem_iff hh₀) rfl rfl
  · rw [ite_eq_right hg, zero_mul]
    exact Finset.sum_eq_zero fun h _ => ite_eq_right fun hh => hg (mem_map_fst.mpr ⟨h, hh⟩)

/-- The log size of a subgroup of `G × H` is the log size of its projection to `G` plus the
log size of its kernel part. -/
theorem logSize_eq_map_fst_add (B : AddSubgroup (G × H)) :
    logSize B =
      logSize (B.map (AddMonoidHom.fst G H)) + logSize (B.comap (AddMonoidHom.inr G H)) := by
  have hP : (0 : ℝ) < Nat.card (B.map (AddMonoidHom.fst G H)) := by exact_mod_cast Nat.card_pos
  have hK : (0 : ℝ) < Nat.card (B.comap (AddMonoidHom.inr G H)) := by
    exact_mod_cast Nat.card_pos
  simp only [logSize]
  rw [natCard_eq_map_fst_mul, bits_mul_pos hP hK]

/-- A difference of independent pairs lies in `B` only if its first coordinate lies in the
projection of `B` and its second coordinate lies in a coset of the kernel part, which is at
most as likely as the kernel part itself. -/
theorem collisionMass_pairLaw_le (p : Law G) (r : Law H) (B : AddSubgroup (G × H)) :
    ∑ x, (pairLaw p r).mass x * cosetMass (pairLaw p r) B x ≤
      (∑ x, p.mass x * cosetMass p (B.map (AddMonoidHom.fst G H)) x) *
        ∑ y, r.mass y * cosetMass r (B.comap (AddMonoidHom.inr G H)) y := by
  set P := B.map (AddMonoidHom.fst G H)
  set K := B.comap (AddMonoidHom.inr G H)
  set cK := ∑ y, r.mass y * cosetMass r K y
  -- The conditional collision weight of the second coordinates given the first difference.
  set I : G → ℝ := fun d => ∑ y, r.mass y * ∑ w, if (d, w - y) ∈ B then r.mass w else 0
    with hIdef
  have hexp : ∑ u, (pairLaw p r).mass u * cosetMass (pairLaw p r) B u =
      ∑ x, ∑ z, p.mass x * p.mass z * I (z - x) := by
    simp only [cosetMass, pairLaw_mass, Fintype.sum_prod_type, Prod.mk_sub_mk]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hIdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hI : ∀ d, I d ≤ (if d ∈ P then 1 else 0) * cK := by
    intro d
    by_cases hd : d ∈ P
    · obtain ⟨h₀, hh₀⟩ := mem_map_fst.mp hd
      rw [ite_eq_left hd, one_mul]
      have hshift : I d = ∑ y, r.mass y * cosetMass r K (y + h₀) := by
        simp only [hIdef, cosetMass]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun w _ => if_congr ?_ rfl rfl
        rw [pair_mem_iff hh₀, sub_sub]
      rw [hshift]
      exact collisionMass_shift_le r K h₀
    · rw [ite_eq_right hd, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      rw [Finset.sum_eq_zero fun w _ => ite_eq_right fun hw => hd (mem_map_fst.mpr ⟨_, hw⟩),
        mul_zero]
  calc ∑ u, (pairLaw p r).mass u * cosetMass (pairLaw p r) B u
      = ∑ x, ∑ z, p.mass x * p.mass z * I (z - x) := hexp
    _ ≤ ∑ x, ∑ z, p.mass x * p.mass z * ((if z - x ∈ P then 1 else 0) * cK) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hI _) (mul_nonneg (p.nonneg x) (p.nonneg z))
    _ = (∑ x, p.mass x * cosetMass p P x) * cK := by
        simp only [cosetMass, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring

/-- The quotient collision entropy of an independent pair at any subgroup `B ≤ G × H` is at
least that of the first coordinate at the projection plus that of the second coordinate at
the kernel part. -/
theorem collision_pairLaw_ge (p : Law G) (r : Law H) (B : AddSubgroup (G × H)) :
    collision p (B.map (AddMonoidHom.fst G H)) + collision r (B.comap (AddMonoidHom.inr G H)) ≤
      collision (pairLaw p r) B := by
  have hP := collisionMass_pos p (B.map (AddMonoidHom.fst G H))
  have hK := collisionMass_pos r (B.comap (AddMonoidHom.inr G H))
  have hle := bits_le_bits (collisionMass_pos (pairLaw p r) B) (collisionMass_pairLaw_le p r B)
  rw [bits_mul_pos hP hK] at hle
  simp only [collision]
  linarith

/-- **Binary additivity of `M_s`.** For lists of laws on `G` and on `H` with least test costs
`m` and `n`, the list of independent pairs on `G × H` has least test cost `m + n`. -/
theorem isLeast_pairLaw {k : ℕ} (p : Fin k → Law G) (r : Fin k → Law H) {s : ℝ} (hs : 0 ≤ s)
    {m n : ℝ}
    (hp : IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) m)
    (hr : IsLeast (Set.range fun K : AddSubgroup H => logSize K + s * ∑ i, collision (r i) K) n) :
    IsLeast (Set.range fun B : AddSubgroup (G × H) =>
      logSize B + s * ∑ i, collision (pairLaw (p i) (r i)) B) (m + n) := by
  obtain ⟨⟨B, hB⟩, hpl⟩ := hp
  obtain ⟨⟨K, hK⟩, hrl⟩ := hr
  refine ⟨⟨B.prod K, ?_⟩, ?_⟩
  · simp only [logSize_prod, collision_pairLaw_prod, Finset.sum_add_distrib] at hB hK ⊢
    rw [← hB, ← hK]
    ring
  · rintro _ ⟨C, rfl⟩
    have h1 := hpl ⟨C.map (AddMonoidHom.fst G H), rfl⟩
    have h2 := hrl ⟨C.comap (AddMonoidHom.inr G H), rfl⟩
    have hcol : ∑ i, collision (p i) (C.map (AddMonoidHom.fst G H)) +
        ∑ i, collision (r i) (C.comap (AddMonoidHom.inr G H)) ≤
          ∑ i, collision (pairLaw (p i) (r i)) C := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => collision_pairLaw_ge (p i) (r i) C
    have hmul := mul_le_mul_of_nonneg_left hcol hs
    simp only at h1 h2 ⊢
    rw [logSize_eq_map_fst_add C]
    linarith

/-! ### Transport along additive equivalences -/

/-- The log size of a subgroup is invariant under additive equivalences. -/
theorem logSize_map_equiv (e : G ≃+ H) (B : AddSubgroup G) :
    logSize (B.map e.toAddMonoidHom) = logSize B := by
  have hcard : (Nat.card (B.map e.toAddMonoidHom) : ℝ) = Nat.card B := by
    rw [natCard_eq_sum_mem, natCard_eq_sum_mem]
    refine (Fintype.sum_equiv e.symm _ _ fun y => if_congr ?_ rfl rfl)
    exact AddSubgroup.mem_map_equiv
  simp only [logSize]
  rw [hcard]

/-- The quotient collision entropy is invariant under additive equivalences. -/
theorem collision_map_equiv (e : G ≃+ H) (p : Law G) (q : Law H)
    (hpq : ∀ x, q.mass (e x) = p.mass x) (B : AddSubgroup G) :
    collision q (B.map e.toAddMonoidHom) = collision p B := by
  have hmem : ∀ x z, e z - e x ∈ B.map e.toAddMonoidHom ↔ z - x ∈ B := fun x z => by
    rw [AddSubgroup.mem_map_equiv, ← map_sub, AddEquiv.symm_apply_apply]
  have hcoset : ∀ x, cosetMass q (B.map e.toAddMonoidHom) (e x) = cosetMass p B x := by
    intro x
    unfold cosetMass
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show e.toEquiv z = e z from rfl, hpq]
    exact if_congr (hmem x z) rfl rfl
  simp only [collision]
  congr 2
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show e.toEquiv x = e x from rfl, hpq, hcoset]

/-- The test cost of a subgroup is invariant under additive equivalences. -/
theorem cost_map_equiv {k : ℕ} (e : G ≃+ H) (p : Fin k → Law G) (q : Fin k → Law H)
    (hpq : ∀ i x, (q i).mass (e x) = (p i).mass x) (s : ℝ) (B : AddSubgroup G) :
    logSize (B.map e.toAddMonoidHom) + s * ∑ i, collision (q i) (B.map e.toAddMonoidHom) =
      logSize B + s * ∑ i, collision (p i) B := by
  simp only [logSize_map_equiv, collision_map_equiv e _ _ (hpq _)]

/-- Least test costs are invariant under additive equivalences. -/
theorem isLeast_map_equiv {k : ℕ} (e : G ≃+ H) (p : Fin k → Law G) (q : Fin k → Law H)
    (hpq : ∀ i x, (q i).mass (e x) = (p i).mass x) (s m : ℝ) :
    IsLeast (Set.range fun B : AddSubgroup H => logSize B + s * ∑ i, collision (q i) B) m ↔
      IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) m := by
  have hcost := cost_map_equiv e p q hpq s
  have hrange : (Set.range fun B : AddSubgroup H => logSize B + s * ∑ i, collision (q i) B) =
      Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B := by
    ext v
    constructor
    · rintro ⟨C, rfl⟩
      refine ⟨C.comap e.toAddMonoidHom, ?_⟩
      simp only
      rw [← hcost, AddSubgroup.map_comap_eq_self_of_surjective e.surjective]
    · rintro ⟨B, rfl⟩
      exact ⟨B.map e.toAddMonoidHom, hcost B⟩
  rw [hrange]

/-! ### Powers -/

/-- The law of `N` independent copies, as a law on the product group `G^N`. -/
def piLaw (p : Law G) (N : ℕ) : Law (Fin N → G) where
  mass x := ∏ j, p.mass (x j)
  nonneg x := Finset.prod_nonneg fun j _ => p.nonneg _
  total := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ => p.total

omit [AddCommGroup G] in
/-- The mass function of `piLaw`. -/
@[simp] theorem piLaw_mass (p : Law G) (N : ℕ) (x : Fin N → G) :
    (piLaw p N).mass x = ∏ j, p.mass (x j) := by
  rfl

/-- Splitting a tuple into its first entry and the rest. -/
private def headTail (N : ℕ) : (Fin (N + 1) → G) ≃+ G × (Fin N → G) where
  toFun x := (x 0, Fin.tail x)
  invFun y := Fin.cons y.1 y.2
  left_inv x := Fin.cons_self_tail x
  right_inv y := by simp
  map_add' _ _ := rfl

omit [Fintype G] in
/-- The inverse of `headTail` prepends the first entry. -/
private theorem headTail_symm_apply (N : ℕ) (y : G × (Fin N → G)) :
    (headTail N).symm y = Fin.cons y.1 y.2 := by
  rfl

/-- The law of `N + 1` copies is the law of a pair of one copy and `N` copies. -/
private theorem pairLaw_headTail (p : Law G) (N : ℕ) (x : Fin (N + 1) → G) :
    (pairLaw p (piLaw p N)).mass (headTail N x) = (piLaw p (N + 1)).mass x := by
  rw [piLaw_mass, Fin.prod_univ_succ]
  rfl

omit [Fintype G] in
/-- The product subgroup `B^{N+1}` corresponds to `B × B^N` under `headTail`. -/
private theorem map_headTail_pi (B : AddSubgroup G) (N : ℕ) :
    (AddSubgroup.pi Set.univ fun _ : Fin (N + 1) => B).map (headTail N).toAddMonoidHom =
      B.prod (AddSubgroup.pi Set.univ fun _ : Fin N => B) := by
  ext ⟨g, y⟩
  rw [AddSubgroup.mem_map_equiv, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_pi,
    headTail_symm_apply]
  simp only [Set.mem_univ, forall_const, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- On a subsingleton group every quotient collision entropy vanishes. -/
theorem collision_eq_zero_of_subsingleton [Subsingleton G] (p : Law G) (B : AddSubgroup G) :
    collision p B = 0 := by
  have hcoset : ∀ x, cosetMass p B x = 1 := fun x => by
    unfold cosetMass
    rw [← p.total]
    refine Finset.sum_congr rfl fun z _ => ite_eq_left ?_
    rw [Subsingleton.elim (z - x) 0]
    exact B.zero_mem
  simp only [collision, hcoset, mul_one, p.total, bits, Real.log_one, zero_div, neg_zero]

omit [Fintype G] in
/-- On a subsingleton group every subgroup has log size zero. -/
theorem logSize_eq_zero_of_subsingleton [Subsingleton G] (B : AddSubgroup G) :
    logSize B = 0 := by
  simp only [logSize, Nat.card_of_subsingleton (⟨0, B.zero_mem⟩ : B), Nat.cast_one, bits,
    Real.log_one, zero_div]

/-- On a subsingleton group every test cost vanishes. -/
theorem cost_eq_zero_of_subsingleton [Subsingleton G] {k : ℕ} (p : Fin k → Law G) (s : ℝ)
    (B : AddSubgroup G) : logSize B + s * ∑ i, collision (p i) B = 0 := by
  simp only [logSize_eq_zero_of_subsingleton, collision_eq_zero_of_subsingleton,
    Finset.sum_const_zero, mul_zero, add_zero]

/-- **Product subgroups.** For the list of product laws, the test cost of the product
subgroup `B^N ≤ G^N` is `N` times the test cost of `B`, for every real `s`. -/
theorem cost_piLaw_pi {k : ℕ} (p : Fin k → Law G) (s : ℝ) (B : AddSubgroup G) (N : ℕ) :
    logSize (AddSubgroup.pi Set.univ fun _ : Fin N => B) +
        s * ∑ i, collision (piLaw (p i) N) (AddSubgroup.pi Set.univ fun _ : Fin N => B) =
      N * (logSize B + s * ∑ i, collision (p i) B) := by
  induction N with
  | zero => rw [cost_eq_zero_of_subsingleton, Nat.cast_zero, zero_mul]
  | succ N ih =>
    rw [← cost_map_equiv (headTail (G := G) N) _ (fun i => pairLaw (p i) (piLaw (p i) N))
      (fun i => pairLaw_headTail (p i) N) s, map_headTail_pi, logSize_prod]
    simp only [collision_pairLaw_prod, Finset.sum_add_distrib]
    push_cast
    linear_combination ih

/-- **Products multiply `M_s`.** If `m` is the least test cost
`log |B| + s ∑ᵢ H₂(q_B Xᵢ)` over subgroups `B ≤ G`, then `N m` is the least test cost for the
list of product laws `Xᵢ^{⊗N}` over all subgroups of `G^N`. -/
theorem isLeast_piLaw {k : ℕ} (p : Fin k → Law G) {s : ℝ} (hs : 0 ≤ s) {m : ℝ}
    (hm : IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) m)
    (N : ℕ) :
    IsLeast (Set.range fun B : AddSubgroup (Fin N → G) =>
      logSize B + s * ∑ i, collision (piLaw (p i) N) B) (N * m) := by
  induction N with
  | zero =>
    refine ⟨⟨⊥, ?_⟩, ?_⟩
    · simp only [cost_eq_zero_of_subsingleton, Nat.cast_zero, zero_mul]
    · rintro _ ⟨B, rfl⟩
      simp only [cost_eq_zero_of_subsingleton, Nat.cast_zero, zero_mul, le_refl]
  | succ N ih =>
    have hpair := isLeast_pairLaw p (fun i => piLaw (p i) N) hs hm ih
    rw [← isLeast_map_equiv (headTail (G := G) N) _ _ fun i => pairLaw_headTail (p i) N]
    convert hpair using 1
    push_cast
    ring

/-- The least test cost `M_s` exists. -/
theorem exists_isLeast_cost {k : ℕ} (p : Fin k → Law G) (s : ℝ) :
    ∃ m, IsLeast (Set.range fun B : AddSubgroup G =>
      logSize B + s * ∑ i, collision (p i) B) m := by
  obtain ⟨B, -, hB⟩ := Set.exists_min_image Set.univ
    (fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) Set.finite_univ
    Set.univ_nonempty
  exact ⟨_, ⟨B, rfl⟩, by rintro _ ⟨C, rfl⟩; exact hB C (Set.mem_univ _)⟩

/-- **`M_s(P^{⊗N}) = N M_s(P)`.** The minimum over subgroups of `G^N` of
`log |B| + s ∑ᵢ H₂(q_B Xᵢ^{⊗N})` is `N` times the minimum over subgroups of `G` of
`log |B| + s ∑ᵢ H₂(q_B Xᵢ)`, for every real `s ≥ 0`. -/
theorem iInf_piLaw {k : ℕ} (p : Fin k → Law G) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    ⨅ B : AddSubgroup (Fin N → G), (logSize B + s * ∑ i, collision (piLaw (p i) N) B) =
      N * ⨅ B : AddSubgroup G, (logSize B + s * ∑ i, collision (p i) B) := by
  obtain ⟨m, hm⟩ := exists_isLeast_cost p s
  rw [← sInf_range, ← sInf_range, hm.csInf_eq, (isLeast_piLaw p hs hm N).csInf_eq]

end ApproximateDuality
