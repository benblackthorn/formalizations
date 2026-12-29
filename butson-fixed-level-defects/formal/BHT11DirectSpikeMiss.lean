module

public import BHT11DirectSectors

public section

namespace BHT11Direct.SpikeCheck
open BHT11Levels (exceptional)
open BHT11Direct.Sectors (Miss)

private theorem unit_of_pair {q : ℕ} [NeZero q] (a b k : ℕ)
    (lo : 1 < a) (hi : a+1 < q) (eq : a*b = q*k+1) : Nonempty (Miss q) := by
  have mul : (a : ZMod q) * (b : ZMod q) = 1 := by
    rw [← Nat.cast_mul, eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, Nat.cast_one]
  let v : (ZMod q)ˣ := ⟨(a : ZMod q), (b : ZMod q), mul, (mul_comm _ _).trans mul⟩
  have recover {x y : ℕ} (hx : x < q) (hy : y < q)
      (e : (x : ZMod q) = (y : ZMod q)) : x = y := by
    have rem : x % q = y % q := (ZMod.natCast_eq_natCast_iff x y q).mp e
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at rem
  refine ⟨⟨v, ?_⟩⟩
  change ¬ ((a : ZMod q) = 1 ∨ (a : ZMod q) = -1)
  rintro (h | h)
  · have aq : a < q := lt_trans (Nat.lt_succ_self a) hi
    exact (ne_of_gt lo) (recover aq (lt_trans lo aq) (by simpa using h))
  · have e : ((a+1 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, h, neg_add_cancel]
    have bad := recover hi (Nat.pos_of_ne_zero (NeZero.ne q)) e
    exact Nat.succ_ne_zero a bad

theorem large {q : ℕ} [NeZero q] (h : ¬ exceptional q) : 4 < q := by
  by_contra bad
  have table : ∀ t : Fin 5, t.val = 0 ∨ exceptional t.val := by
    unfold exceptional
    decide
  exact (table ⟨q, Nat.lt_succ_of_le (le_of_not_gt bad)⟩).elim (NeZero.ne q) h

theorem miss {q : ℕ} [NeZero q] (h : ¬ exceptional q) : Nonempty (Miss q) := by
  have gt := large h
  have odd_case (t : ℕ) (e : q = 2*t+1) : Nonempty (Miss q) := by
    refine unit_of_pair (q := q) 2 (t+1) 1 (by decide)
      (lt_trans (by decide : 3 < 4) gt) ?_
    rw [e]; ring
  have lo (n : ℕ) : 1 < 2*n+3 := Nat.succ_lt_succ (Nat.succ_pos (2*n+1))
  have hi (n b : ℕ) (e : q = 2*n+5+b) : 2*n+3+1 < q := by
    change 2*n+5 ≤ q
    rw [e]
    exact Nat.le_add_right _ _
  have residue (m : ℕ) :
      ∃ d : ℕ, m = 4*d ∨ m = 4*d+1 ∨ m = 4*d+2 ∨ m = 4*d+3 := by
    induction m with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ m ih =>
      obtain ⟨d, hm⟩ := ih
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨d, Or.inr (Or.inl rfl)⟩
      · exact ⟨d, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨d, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨d.succ, Or.inl rfl⟩
  obtain ⟨d,hd⟩ := residue q
  rcases hd with e | e | e | e
  · cases d with
    | zero => exact (NeZero.ne q e).elim
    | succ d =>
      cases d with
      | zero => exact (ne_of_gt gt e).elim
      | succ n =>
        have eq : q = 4*n+8 := e
        refine unit_of_pair (q := q) (2*n+3) (2*n+3) (n+1) (lo n)
          (hi n (2*n+3) (by rw [eq]; ring)) ?_
        rw [eq]; ring
  · exact odd_case (2*d) (by rw [e]; ring)
  · cases d with
    | zero => exact (ne_of_gt (lt_trans (by decide : 2 < 4) gt) e).elim
    | succ d =>
      cases d with
      | zero => exact (h (Or.inr (Or.inr (Or.inr (Or.inr e))))).elim
      | succ n =>
        have eq : q = 4*n+10 := e
        refine unit_of_pair (q := q) (2*n+3) (2*n^2+12*n+17) (n^2+5*n+5)
          (lo n) (hi n (2*n+5) (by rw [eq]; ring)) ?_
        rw [eq]; ring
  · exact odd_case (2*d+1) (by rw [e]; ring)

end BHT11Direct.SpikeCheck
