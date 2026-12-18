module

public import ConductorDescent.Support.Nineteen.FinalBlocks
import ConductorDescent.Support.Nineteen.SevenPhases
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Interval.Primary
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Boundary.Splitting

/-!
# When the ratio has order dividing seventy-seven
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair)

variable {k : ℕ} {A B : Row} {R : Lags} {a b : ℂ}

theorem outside_seventy_seven (pair : Pair k A B) (lags : InverseLags k A B R)
    (d : 7 ∣ k) (e : 11 ∣ k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag A = {1} + cycleBag 7 a + cycleBag 11 b)
    (ne : (a * star b) ^ 77 ≠ 1) : 76 ≤ totalNonbase R := by
  rw [add_assoc] at eq
  have whole : cycleBag 7 a + cycleBag 11 b ≤ rowBag A := eq.symm ▸ le_add_self
  obtain ⟨S,T,dis,l,r,m,n,left,right⟩ := mixed_blocks pair (by decide) (by decide)
    ha hb whole le_rfl le_rfl (by rw [card_cycleBag]; decide) (by rw [card_cycleBag]; decide)
  have hx : a ∈ S.val.map A := left.symm ▸ cycle_mem (by decide) (letter_ne_zero pair.hk ha) rfl
  have hy : b ∈ T.val.map A := right.symm ▸ cycle_mem (by decide) (letter_ne_zero pair.hk hb) rfl
  obtain ⟨x,sx,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨y,sy,rfl⟩ := Multiset.mem_map.mp hy
  rw [star_eq_inv pair.hk hb,← div_eq_mul_inv] at ne
  have cap := (rectangle_budget pair lags (by decide) (by decide)
    (by decide) d e dis l r).2.2 ⟨x,sx,y,sy,ne⟩
  rw [m,n,card_cycleBag,card_cycleBag] at cap
  omega

private theorem fifth_eleven (hk : 0 < k) (d : 5 ∣ k) (e : 11 ∣ k)
    (hb : b ∈ roots k) (one : deletePrimary k 11 b = 1) : primaryProjection k 5 b = 1 := by
  obtain ⟨_,_,_,_,p,_,_,_,_,_⟩ := projection_preserves_cycles.{0} k 11 hk (by decide) e
  obtain ⟨_,_,_,_,q,_,_,_,_,_⟩ := projection_preserves_cycles.{0} k 5 hk Nat.prime_five d
  have h : primaryProjection k 11 b ∈ roots k := letter_pow hb
  rw [deletePrimary,star_eq_inv hk.ne' h,← div_eq_mul_inv,
    div_eq_one_iff_eq (letter_ne_zero hk.ne' h)] at one
  have z : b ∈ roots (11 ^ k.factorization 11) := one.symm ▸ p b hb
  have cp : Nat.Coprime (5 ^ k.factorization 5) (11 ^ k.factorization 11) :=
    ((show Nat.Coprime 5 11 by decide).pow_left _).pow_right _
  exact Interval.coprime_roots cp (q b hb) (letter_pow z)

theorem inside_seventy_seven (pair : Pair k A B) (lags : InverseLags k A B R)
    (m : Mixed k 7 11 A) (n : Mixed k 7 11 B) (cap : totalNonbase R ≤ 64) (x : Time) :
    primaryProjection k 5 (A x) = 1 := by
  obtain ⟨P⟩ := m.divide pair
  obtain ⟨_,_,d,e,_⟩ := P.form.form
  obtain ⟨a,ha,b,hb,h⟩ := m
  have eq : rowBag A = {1} + cycleBag 7 a + cycleBag 11 b := by
    rcases h with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,h⟩ <;> first | assumption | omega
  have phase := same_phase pair lags ⟨a,ha,b,hb,h⟩ n hb (.inr (eq.trans (add_assoc _ _ _)))
  have one := fifth_eleven pair.odd.pos (Pair_five pair) e hb phase
  have ab : (a * star b) ^ 77 = 1 := by
    by_contra ne
    have := outside_seventy_seven pair lags d e ha hb eq ne
    omega
  rw [star_eq_inv pair.hk hb,← div_eq_mul_inv,div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero pair.hk hb))] at ab
  have mem : A x ∈ rowBag A := Multiset.mem_map.mpr ⟨x,Finset.mem_val.mpr (Finset.mem_univ x),rfl⟩
  rw [eq,add_assoc,Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_add] at mem
  have same : A x = 1 ∨ A x ^ 77 = b ^ 77 := by
    refine mem.imp_right ?_
    rintro (u | v)
    · change A x ^ (7 * 11) = b ^ 77
      rw [← ab,pow_mul,cycle_power (by decide) u,← pow_mul]
    change A x ^ (11 * 7) = b ^ (11 * 7)
    rw [pow_mul,cycle_power (by decide) v,← pow_mul]
  rcases same with z | z
  · rw [z,primaryProjection,one_pow]
  obtain ⟨_,_,_,_,p,_,_,_,_,_⟩ :=
    projection_preserves_cycles.{0} k 5 pair.odd.pos Nat.prime_five (Pair_five pair)
  apply Interval.coprime_roots ((show Nat.Coprime 5 77 by decide).pow_left _)
    (p _ (pair.row x))
  rw [primaryProjection,pow_right_comm,z,pow_right_comm]
  exact (congrArg (fun y : ℂ => y ^ 77) one).trans (one_pow _)

end Order19

end ConductorDescent.Statements
