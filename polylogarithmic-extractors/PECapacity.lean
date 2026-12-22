module

public import PEBookResults
import PECapacityPrice
import PECodecMany
import PECodecRandomBatch

/-! # Fixed rate margins for feedback and batch codes -/

public section
noncomputable section

namespace PolylogExtractors.SplitState

/-- Choose the programs first. Only the error rate and the threshold depend on
the number of reports and the reciprocal margin. -/
theorem margins :
  Paper.reportCost ∧ ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    (∀ d : Bool,
      Family (fun i : ManyCases A C d => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
        (fun i => ManyWorks i.val.1 d i.val.2)) ∧
    ∀ t q : ℕ, 1 ≤ t → 1 ≤ q → ∃ v N : ℕ, 1 ≤ v ∧
      ∀ p : Params, N ≤ p.n → 1 ≤ p.m → 1 ≤ p.b → v*p.b ≤ p.n →
        (∀ d : Bool,
          let a := if d then t else t/2+1
          p.n ≤ q*(p.n-(p.ℓ+a*p.m)) → ManyRoom A C d p t) ∧
        (p.n ≤ q*(2*p.n-((t+1)*p.m+2*p.ℓ)) →
          ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m),
            ManyWorks p false t E D) := by
  obtain ⟨A,hA,_,_,many⟩ := all_programs
  obtain ⟨C,hC,F⟩ := many
  refine ⟨report_cost,A,C,hA,hC,F,?_⟩
  intro t q ht hq
  let S := C*t*(t*q)^A
  let R := S+batchSlack t+6
  let v := 4*q*R
  have hR : 0 < R := by unfold R; omega
  have hv : 1 ≤ v := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hq) hR
  obtain ⟨N,hN,eventual⟩ := Harvest.Scale.eventual v 1
  refine ⟨v,N,hv,?_⟩
  intro p hn hm hb hp
  have hn₁ : 1 ≤ p.n := (show 1 ≤ 2 by decide).trans (hN.trans hn)
  have hs := eventual p.n hn
  rw [pow_one] at hs
  let u := p.b+scale p.n
  have hu : 1 ≤ u := hb.trans (Nat.le_add_right _ _)
  have pos : 0 < R*u := Nat.mul_pos hR hu
  have bound : 2*q*(R*u) ≤ p.n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2*(2*q*(R*u)) = v*p.b+v*scale p.n := by unfold v u; ring
      _ ≤ p.n+p.n := Nat.add_le_add hp hs
      _ = 2*p.n := (two_mul p.n).symm
  have budget {g : ℕ} (e : p.n ≤ q*g) : 2*(R*u) ≤ g := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [← Nat.mul_assoc, Nat.mul_comm q 2]
    exact bound.trans e
  constructor
  · intro d
    dsimp only
    intro e
    have shift : Many.group d t+1 = if d then t else t/2+1 := by
      cases d
      · rfl
      · exact Nat.sub_add_cancel ht
    let g := Many.deficit d p t
    have hg : p.n ≤ q*g := by
      unfold g Many.deficit
      rw [shift]
      exact e
    have w := budget hg
    have paid : S*u ≤ g :=
      (Nat.mul_le_mul_right u (show S ≤ R by unfold R; omega)).trans (by omega)
    refine ⟨hm,hb,ht,show 0 < g by omega,Or.inr ?_⟩
    calc
      C*t*u*(t*p.n)^A ≤ C*t*u*(t*(q*g))^A :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left t hg) A)
      _ = S*u*g^A := by
        rw [← Nat.mul_assoc t q g, mul_pow]
        unfold S
        ac_rfl
      _ ≤ g*g^A := Nat.mul_le_mul_right _ paid
  · intro e
    have w := budget e
    have cost : 2*p.b+Nat.clog 2 (2*p.n)+batchSlack t ≤ R*u := by
      have extra : 2*p.b+Nat.clog 2 (2*p.n) ≤ 6*u := by unfold u scale; omega
      calc
        _ ≤ 6*u+batchSlack t*u := Nat.add_le_add extra (Nat.le_mul_of_pos_right _ hu)
        _ = (6+batchSlack t)*u := (Nat.add_mul _ _ _).symm
        _ ≤ R*u := Nat.mul_le_mul_right u (by unfold R; omega)
    have pair : 2*p.m ≤ (t+1)*p.m := Nat.mul_le_mul_right p.m (by omega)
    exact randomBatch t ht p hn₁ hm hb (by omega) (by omega)

end PolylogExtractors.SplitState
