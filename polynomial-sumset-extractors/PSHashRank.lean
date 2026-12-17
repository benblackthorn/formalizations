module

public import PSBlocks
import PSHash

/-! Product rank from coordinate sampling, linear hashing and successive cuts. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- For the hash selected by `linear_hash` on S₀ with R = 2^h, the squared frequency
bound and h ≥ 2(e + n) + 1 imply that each fiber has at most |S₀| / 2^(e + n) points. -/
private theorem hash_fiber_bound {m s h e n : ℕ} (hbits : (e + n) * 2 + 1 ≤ h)
    (hhash : m ^ 2 * 2 ^ h * 2 ^ h ≤ s ^ 2 * (2 ^ h + 2 ^ h)) :
    m * 2 ^ e * 2 ^ n ≤ s := by
  have hs : m ^ 2 * 2 ^ h ≤ s ^ 2 * 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := h) (by decide : 0 < 2))
    rw [mul_assoc (s ^ 2), two_mul]
    exact hhash
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [mul_assoc m, ← pow_add, mul_pow, ← pow_mul, mul_assoc, ← pow_succ]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbits)).trans hs

private theorem bits_for_cuts {d k B n : ℕ} (hd : 2 ≤ d) (hB : 0 < B)
    (hn : 1 ≤ n) (hsize : 4 * d * B * n ≤ k) :
    (2 * ((d - 2) * n) + 2 + n) * 2 + 1 ≤ k / B := by
  have h : 4 * (d * n) ≤ k / B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    rw [← mul_assoc, mul_right_comm]
    exact hsize
  have hdn : (d - 2) * n + 2 * n = d * n := by
    rw [← add_mul, Nat.sub_add_cancel hd]
  omega

/-- On every sufficiently large subset of the retained words, the same blocks
give product rank at least a constant times `k ^ (d - 2)`. -/
theorem block_rank_of_sampling (d : ℕ) (hd : 2 ≤ d) (hg : GroupSampling d)
    (hc : BlockCuts) : BlockRank d := by
  obtain ⟨K, B, hK, hB, hbudget, sample⟩ := hg
  let L := 4 * d * B
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hB
  refine ⟨max K L, L, (2 * L) ^ (d - 2), hK.trans_le (le_max_left _ _), hL,
    Nat.pow_pos (Nat.mul_pos (by decide) hL), ?_⟩
  intro a k hk hka had S hS
  obtain ⟨hKk, hLk⟩ := max_le_iff.mp hk
  obtain ⟨S₀, G, hsub, hhalf, hdisj, hsupport, hfreq⟩ := sample a k hKk hka had S hS
  let h := k / B
  let n := k / L
  have hn : 1 ≤ n := (Nat.one_le_div_iff hL).mpr hLk
  have pick (i : Fin (d - 2)) :=
    linear_hash a a h (2 ^ h) S₀ id (G i) (Nat.pow_pos (by decide)) (hfreq i)
  choose u hu hhash using pick
  refine ⟨S₀, h, u, Finset.univ.biUnion G, hsub, hhalf, ?_, ?_, hsupport, ?_, ?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right h hbudget).trans (Nat.mul_div_le k B)
  · intro i j hij b c p
    by_cases hp : p ∈ G i
    · exact Or.inr (hu j c p (Finset.disjoint_left.mp (hdisj hij) hp))
    · exact Or.inl (hu i b p hp)
  · intro i b p hp
    exact hu i b p fun hi => hp (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  intro T hT hlarge
  have hne : T.Nonempty := Finset.card_pos.mp ((Nat.pow_pos (by decide)).trans_le hlarge)
  have hbits := bits_for_cuts hd hB hn (Nat.mul_div_le k L)
  have hrank : n ^ (d - 2) ≤ spanDim (products u '' (T : Set (V a))) := by
    apply hc a (d - 2) h n u T hne
    intro i z
    have hf := hash_fiber_bound hbits (hhash i z)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n) (by decide : 0 < 2))
    calc
      _ ≤ (S₀.filter fun x => blockValues (u i) x = z).card *
          2 ^ (2 * ((d - 2) * n) + 2) * 2 ^ n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Finset.card_le_card (Finset.filter_subset_filter _ hT)))
      _ ≤ S₀.card := hf
      _ ≤ 2 ^ k := (Finset.card_le_card hsub).trans_eq hS
      _ = 2 ^ (k - n) * 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self k L)]
      _ ≤ T.card * 2 ^ n := Nat.mul_le_mul_right _ hlarge
  have hkn : k ≤ 2 * L * n := by
    calc
      k ≤ L * (n + 1) := (Nat.lt_mul_div_succ k hL).le
      _ ≤ L * (n + n) := Nat.mul_le_mul_left L (Nat.add_le_add_left hn _)
      _ = 2 * L * n := by rw [mul_add, two_mul, add_mul]
  have hpow := Nat.pow_le_pow_left hkn (d - 2)
  rw [mul_pow] at hpow
  exact hpow.trans (Nat.mul_le_mul_left _ hrank)

end PolynomialSums
