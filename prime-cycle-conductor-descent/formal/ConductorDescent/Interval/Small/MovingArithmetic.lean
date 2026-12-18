module

public import ConductorDescent.Interval.Small.MovingCounts

/-!
# A nontrivial label cannot have the required number of periods
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

/-- Number of changed labels at a shift outside the period subgroup.
Each of the two p-cycles accounts for p changes if p divides m,
and p − 1 otherwise. -/
@[expose]
def moved (p m : ℕ) : ℕ := if p ∣ m then 2 * p else 2 * (p - 1)

/-- Length of the blocks giving one of each letter, or zero when
all blocks project to single letters. -/
def spread (p m : ℕ) := if p ∣ m then 0 else p

private def entries (u d : ℕ) : List ℕ := if d = u then [1] else [0, d]
private def equal (u d e : ℕ) : List ℕ :=
  if d = u then [e] else if e = u then [d] else [0, d * e]

private def diagonal (u d : ℕ) := if d = u then d else d * d

private theorem spread_iff {p m d : ℕ} (pos : 0 < d) :
    d = spread p m ↔ d = p ∧ ¬p ∣ m := by
  unfold spread
  split <;> simp_all [Nat.ne_of_gt pos]

private theorem entry {d c : ℕ} (pos : 0 < d) (h : mass p m d c) :
    c ∈ entries (spread p m) d := by
  unfold entries
  unfold mass at h
  simp only [spread_iff pos]
  split <;> simp_all

private theorem hits {d e c : ℕ} (pd : 0 < d) (pe : 0 < e) (h : joint p m d e c) :
    c ∈ equal (spread p m) d e := by
  unfold equal
  unfold joint at h
  simp only [spread_iff pd, spread_iff pe]
  split_ifs <;> simp_all

private theorem diag {d : ℕ} (p m : ℕ) (pos : 0 < d) :
    diagonal (spread p m) d = self p m d := by
  unfold diagonal self
  simp only [spread_iff pos]

private def totals (x y z : List ℕ) : List ℕ :=
  x.flatMap fun a => y.flatMap fun b => z.map fun c => a + b + c

private theorem add_three {x y z : List ℕ} {a b c : ℕ} (u : a ∈ x) (v : b ∈ y) (w : c ∈ z) :
    a + b + c ∈ totals x y z :=
  List.mem_flatMap.mpr ⟨a, u, List.mem_flatMap.mpr ⟨b, v, List.mem_map.mpr ⟨c, w, rfl⟩⟩⟩

/-- Compute the only possible number of periods from the agreement
total. It must be positive and divide both the length and the
number of ones. -/
private def rejects (n d u c h : ℕ) : Prop :=
  let s := (h + d * n - n * n) / d
  0 < s → s ∣ n → s ∣ c → (u = 0 → c < n) → h + d * n ≠ n * n + d * s

private def test (n p y z u : ℕ) : Prop :=
  let d := if u = 0 then 2 * p else 2 * (p - 1)
  ∀ v ∈ totals (entries u 5) (entries u y) (entries u z),
  ∀ j ∈ totals (equal u 5 y) (equal u 5 z) (equal u y z),
    let w := diagonal u 5 + diagonal u y + diagonal u z + 2 * j
    if 5 + y + z = n + 1 then
      0 < v → rejects n d u (v - 1) (w - (2 * (v - 1) + 1))
    else rejects n d u (v + 1) (w + 2 * v + 1)

private instance (n d u c h : ℕ) : Decidable (rejects n d u c h) := by
  unfold rejects
  infer_instance

private instance (n p y z u : ℕ) : Decidable (test n p y z u) := by
  unfold test
  infer_instance

private theorem grid {n p y z : ℕ} (m : ℕ)
    (cases : (n = 16 ∧ p = 5 ∧ y = 5 ∧ z = 5) ∨
      (n = 16 ∧ p = 5 ∧ y = 5 ∧ z = 7) ∨
      (n = 18 ∧ p = 7 ∧ y = 5 ∧ z = 7) ∨
      (n = 18 ∧ p = 7 ∧ y = 7 ∧ z = 7)) : test n p y z (spread p m) := by
  unfold spread
  split <;>
    rcases cases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem incompatible {n y z s c h v w : ℕ}
    (cases : n = 16 ∧ p = 5 ∨ n = 18 ∧ p = 7)
    (ys : y = 5 ∨ y = 7) (zs : z = 5 ∨ z = 7) (order : y ≤ z)
    (small : p ∣ m → c < n) (dv : s ∣ n) (dc : s ∣ c)
    (total : h + moved p m * n = n * n + moved p m * s)
    (eq : counts p m 5 y z v w)
    (sign : (5 + y + z = n + 1 ∧ v = c + 1 ∧ w = h + 2 * c + 1) ∨
      (5 + y + z + 1 = n ∧ v + 1 = c ∧ w + 2 * v + 1 = h)) : False := by
  have classify : (n = 16 ∧ p = 5 ∧ y = 5 ∧ z = 5) ∨
      (n = 16 ∧ p = 5 ∧ y = 5 ∧ z = 7) ∨
      (n = 18 ∧ p = 7 ∧ y = 5 ∧ z = 7) ∨
      (n = 18 ∧ p = 7 ∧ y = 7 ∧ z = 7) := by
    have len := sign.imp (fun t => t.1) (fun t => t.1)
    clear small dv dc total eq sign
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases ys with rfl | rfl <;>
      rcases zs with rfl | rfl <;> simp_all
  have py : 0 < y := by rcases ys with rfl | rfl <;> decide
  have pz : 0 < z := by rcases zs with rfl | rfl <;> decide
  have pp : 0 < p := by rcases cases with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have pn : 0 < n := by rcases cases with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have pd : 0 < moved p m := by
    rcases cases with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> unfold moved <;> split <;> decide
  clear cases ys zs order
  obtain ⟨a,b,d,i,j,l,ha,hb,hd,hi,hj,hl,vc,wh⟩ := eq
  have hv := add_three (entry (by decide) ha) (entry py hb) (entry pz hd)
  have hw := add_three (hits (by decide) py hi) (hits (by decide) pz hj) (hits py pz hl)
  have check := grid m classify v (vc.symm ▸ hv) _ hw
  have ds : (if spread p m = 0 then 2 * p else 2 * (p - 1)) = moved p m := by
    unfold moved spread
    by_cases h : p ∣ m <;> simp [h, pp.ne']
  clear classify ha hb hd hi hj hl hv hw vc
  dsimp only at check
  rw [ds, diag p m (by decide : 0 < 5), diag p m py, diag p m pz, ← wh] at check
  have bad : rejects n (moved p m) (spread p m) c h := by
    rcases sign with ⟨eq, rfl, rfl⟩ | ⟨eq, rfl, rfl⟩
    · rw [ite_eq_left eq] at check
      specialize check (by omega)
      rw [Nat.add_sub_cancel] at check
      convert check using 1
      omega
    · rw [ite_eq_right (show 5 + y + z ≠ n + 1 by omega)] at check
      exact check
  have val : (h + moved p m * n - n * n) / moved p m = s := by
    rw [total, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ pd]
  unfold rejects at bad
  dsimp only at bad
  rw [val] at bad
  apply bad (Nat.pos_of_dvd_of_pos dv pn) dv dc _ total
  unfold spread
  split
  · exact fun _ => small (by assumption)
  · exact fun h => (pp.ne' h).elim

end SingleShift

end ConductorDescent.Interval.Small
