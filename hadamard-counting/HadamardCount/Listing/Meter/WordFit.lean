/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.WordAllowance

/-!
# Values of the prefix test fit a word

`entry_le` bounds the absolute value of each entry of `G` by `maxEntry G`. This maximum
is zero when `G` has no entries. Take a prefix of at most `m` radix codes,
each below `(2E+1)^n`. By `prefixTest_safe`, every value the prefix test holds has absolute
value at most `limit E n G`. This includes negative products of coordinates and every
partial sum of a dot product.
-/

public section


namespace HadamardCount.Listing.Instructions

theorem entry_le {m : ℕ} (G : ZMat m m) (i j : Fin m) : (G i j).natAbs ≤ maxEntry G := by
  apply le_trans (Finset.le_sup (s := Finset.univ) (f :=
    fun j => (G i j).natAbs) (Finset.mem_univ j))
  apply Finset.le_sup (f := fun i => Finset.univ.sup fun j => (G i j).natAbs)
  simp

/-- Upper bound on the absolute value of every intermediate integer held while evaluating
`prefixTest`. -/
@[expose] def limit {m : ℕ} (E n : ℕ) (G : ZMat m m) : ℕ :=
  (radix E)^n + n*E^2 + E^2 + m*m + m + n + maxEntry G + radix E + E + 16

private theorem flag_le (P : Prop) [Decidable P] {L : ℕ} (h : 1 ≤ L) : (flag P).natAbs ≤ L :=
    by
  by_cases hp : P <;> simp [flag,hp,h]

private theorem code_le {p : List ℕ} {Q : ℕ} (hp : ∀ a ∈ p, a < Q) (i : ℕ) :
    (p.reverse[i]?).getD 0 ≤ Q := by
  cases he : p.reverse[i]? with
  | none => simp
  | some a =>
    have h := hp a (List.mem_reverse.mp (List.mem_of_getElem? he))
    simpa using h.le

private theorem safe_pow {m E n : ℕ} (G : ZMat m m) (p : List ℕ) {j : ℕ} (hj : j ≤ n) :
    (powRadix j : Expr m).safe E (limit E n G) G p := by
  have hb : 0 < radix E := by dsimp [radix]; omega
  have hpow : ∀ k ≤ n, (radix E)^k ≤ (radix E)^n := fun k hk => Nat.pow_le_pow_right hb hk
  induction j with
  | zero => simp [powRadix,Expr.safe,Expr.eval,limit]
  | succ j ih =>
    refine ⟨ih (by omega), ?_, ?_⟩
    · simp [Expr.safe,Expr.eval,limit]; omega
    · change ((powRadix (j+1) : Expr m).eval E G p).natAbs ≤ _
      rw [eval_powRadix]
      simp only [Int.natAbs_natCast]; unfold limit
      have h := hpow (j+1) hj
      omega

private theorem natAbs_decode (E m n : ℕ) (p : List ℕ) (i : Fin m) (j : Fin n) :
    (decode E m n p i j).natAbs ≤ E := by
  rw [decode_row]
  have hh := decodeRow_bounds E n ((p.reverse[i.val]?).getD 0) j
  omega

private theorem safe_coord {m E n : ℕ} (G : ZMat m m) (p : List ℕ)
    (hp : ∀ a ∈ p, a < (radix E)^n) (i : Fin m) (j : Fin n) :
    (coord i j).safe E (limit E n G) G p := by
  have hm := Nat.mod_lt ((p.reverse[i.val]?).getD 0 / (radix E)^j.val)
    (by dsimp [radix]; omega : 0 < radix E)
  have hw := code_le hp i.val
  have hd := Nat.div_le_self ((p.reverse[i.val]?).getD 0) ((radix E)^j.val)
  have he := natAbs_decode E m n p i j
  refine ⟨⟨⟨?_,safe_pow G p j.isLt.le, ?_⟩,?_,?_⟩,?_,?_⟩
  · simp only [Expr.safe,Expr.eval,Int.natAbs_natCast,wordAt_eq]; unfold limit; omega
  · simp only [Expr.eval,Op.act,eval_powRadix,Int.toNat_natCast,wordAt_eq, Int.natAbs_natCast];
      unfold limit; omega
  · simp [Expr.safe,Expr.eval,limit]; omega
  · simp only [Expr.eval,Op.act,eval_powRadix, Int.toNat_natCast, wordAt_eq, Int.natAbs_natCast];
      unfold limit; omega
  · simp [Expr.safe,Expr.eval,limit]; omega
  · change ((coord i j : Expr m).eval E G p).natAbs ≤ _
    rw [eval_coord]; unfold limit; omega

private theorem safe_dot {m E : ℕ} (n : ℕ) (G : ZMat m m) (p : List ℕ)
    (hp : ∀ a ∈ p, a < (radix E)^n) (i j : Fin m) :
    (dot n i j).safe E (limit E n G) G p := by
  have hh (k : Fin n) :
      (decode E m n p i k * decode E m n p j k).natAbs ≤ E^2 := by
    rw [Int.natAbs_mul,pow_two]
    exact Nat.mul_le_mul (natAbs_decode E m n p i k) (natAbs_decode E m n p j k)
  refine ⟨by unfold limit; omega, ?_,?_⟩
  · intro k
    refine ⟨safe_coord G p hp i k, safe_coord G p hp j k, ?_⟩
    simp only [Expr.eval,Op.act,eval_coord]
    unfold limit; have h := hh k; omega
  · simp only [Expr.eval,Op.act,eval_coord]
    apply le_trans (Finset.sum_le_sum fun k _ => hh k)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
      using (show n*E^2 ≤ limit E n G by unfold limit; omega)

private theorem safe_bool {m E L : ℕ} {G : ZMat m m} {p : List ℕ} {x y : Expr m} {op : Op}
    (ho : op = .le ∨ op = .eq ∨ op = .conj ∨ op = .disj)
    (h1 : 1≤L) (hx : x.safe E L G p) (hy : y.safe E L G p) :
    (Expr.bin op x y).safe E L G p := by
  refine ⟨hx,hy,?_⟩
  rcases ho with rfl|rfl|rfl|rfl <;> exact flag_le _ h1

private theorem safe_letter {m E L : ℕ} {G : ZMat m m} {p : List ℕ} (D : Alphabet) (x : Expr m)
    (h1 : 1≤L) (hx : x.safe E L G p) : (letter D x).safe E L G p := by
  have hi (z : ℤ) (hz : z.natAbs≤L) : (Expr.lit z : Expr m).safe E L G p := hz
  have hc (z : ℤ) (hz : z.natAbs≤L) : (Expr.bin .eq x (.lit z)).safe E L G p :=
    safe_bool (Or.inr (Or.inl rfl)) h1 hx (hi z hz)
  have d {a b : Expr m} := @safe_bool m E L G p a b Op.disj (Or.inr (Or.inr (Or.inr rfl))) h1
  cases D with
  | integers => exact hi 1 h1
  | sign => exact d (hc 1 h1) (hc (-1) h1)
  | ternary => exact d (hc (-1) h1) (d (hc 0 (Nat.zero_le _)) (hc 1 h1))

/-- On a prefix of at most `m` radix codes below `(2E+1)^n`, every value the prefix test
holds, on a failing prefix too and every partial sum included, has absolute value at most
`limit E n G`. -/
theorem prefixTest_safe {m E n : ℕ} (D : Alphabet) (G : ZMat m m) (p : List ℕ)
    (hlen : p.length≤m) (hp : ∀ a ∈ p, a < (radix E)^n) :
    (prefixTest m n D).safe E (limit E n G) G p := by
  let L := limit E n G
  have h1 : 1≤L := by dsimp [L,limit]; omega
  have hm : m≤L := by dsimp [L,limit]; omega
  have hn : n≤L := by dsimp [L,limit]; omega
  have hg : maxEntry G≤L := by dsimp [L,limit]; omega
  have sl : (Expr.len : Expr m).safe E L G p := by change p.length ≤ _; exact hlen.trans hm
  have lit (z : ℤ) (hz : z.natAbs≤L) : (Expr.lit z : Expr m).safe E L G p := hz
  have atg (i j : Fin m) : (Expr.atG i j).safe E L G p := (entry_le G i j).trans hg
  have le' {x y : Expr m} := @safe_bool m E L G p x y Op.le (Or.inl rfl) h1
  have eq' {x y : Expr m} := @safe_bool m E L G p x y Op.eq (Or.inr (Or.inl rfl)) h1
  have and' {x y : Expr m} := @safe_bool m E L G p x y Op.conj (Or.inr (Or.inr (Or.inl rfl))) h1
  have or' {x y : Expr m} := @safe_bool m E L G p x y Op.disj (Or.inr (Or.inr (Or.inr rfl))) h1
  have ina (i : Fin m) : (inactive i).safe E L G p := le' sl (lit i.val (i.isLt.le.trans hm))
  have all' {k : ℕ} {f : Fin k → Expr m} (hk : k≤L) (h : ∀ i, (f i).safe E L G p) :
      (Expr.all k f).safe E L G p := ⟨hk,h1,h⟩
  unfold prefixTest
  refine and' ?_ (and' ?_ (and' ?_ ?_))
  · exact le' sl (lit m hm)
  · exact all' hm (fun i => le' (lit 0 (Nat.zero_le _)) (atg i i))
  · exact all' hm (fun i => or' (ina i) (all' hn (fun j =>
      safe_letter D _ h1 (safe_coord G p hp i j))))
  · exact all' hm (fun i => all' hm (fun j => or' (ina i) (or' (ina j)
      (eq' (safe_dot n G p hp i j) (atg i j)))))

end HadamardCount.Listing.Instructions
