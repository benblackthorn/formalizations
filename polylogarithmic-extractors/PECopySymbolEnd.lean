module

public import PECopySymbolLabels
import PECopySymbolPrefix

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Turning a marker list into a simulator -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : Decoder n m}

/-- A marker becomes a copy directive. All rejections are assigned the same symbol. -/
theorem from_marker (src : ∀ z, Source (μ z) 0)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (h : PrivateList ⟨n,m,0,b⟩ false t μ D) (r : Word m) :
    CopySymbols t μ (fun s => (D s).getD r) (1/(2:ℝ)^b) := by
  intro F
  obtain ⟨a,l,e⟩ := fixed_calls (ℓ := 0) D F
  let W (s : WordPair n) : WordPair 0 × (Fin t → Report m) :=
    ((0,0),history D a (0,0) s t)
  let J (q : WordPair 0 × (Fin t → Report m)) (i : Fin t) :=
    (q.2 i).map (fun v => v.getD r)
  let G := decodedList (fun s => (D s).getD r) F
  have v := independent_source n
  have c := History.source_zero (Net.marg_pos v.1 (J ∘ W)) (label_mass v (J ∘ W))
  refine ⟨_,c,?_⟩
  intro z
  have eq (s : WordPair n) (w : 0 < μ z s) : G s = substitute z (J (W s)) := by
    funext i
    simp only [G,decodedList,substitute,J,W,e,report]
    split
    · next f => rw [f,ok z s w]; rfl
    rfl
  have y : tv (marginalLaw (μ z) W) (marginalLaw (independent n) W) ≤ 1/(2:ℝ)^b :=
    h _ .stop a (.inr l) z
  refine Code.tv_le (label_mass (src z) G) (label_mass c (substitute z)) ?_
  intro U u
  rw [test_label,test_label,test_label,sub_le_iff_le_add']
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_))
    (compare (src z) v y (fun q => U (substitute z (J q))) (fun _ => u _))
  rcases ((src z).1 s).eq_or_lt with d|d
  · rw [← d,zero_mul,zero_mul]
  exact congrArg (fun x => μ z s * U x) (eq s d)

end PolylogExtractors.SplitState.Copies

end

/-! ## Both directions for one-to-many codes -/

section

open Classical Finset
namespace PolylogExtractors.SplitState

private theorem symbols_converse {n m t b : ℕ}
    {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}
    (v : Copies.Valid t b μ D) : (t+1)*(m-1)+2*b ≤ 2*n+8 := by
  let r := t/2
  let u := t-r
  have e : r+u = t := by unfold u r; omega
  have s : Copies.Valid (r+u) b μ D := e.symm ▸ v
  obtain ⟨A⟩ := v.alphabet
  have hk : 1 ≤ m-1 := by have := v.message; omega
  have rl : 1 ≤ r := by have := v.reports; unfold r; omega
  have hl : 1 ≤ r*(m-1) := Nat.mul_pos rl hk
  have x : r*(m-1) ≤ u*(m-1) := Nat.mul_le_mul_right _ (by unfold u r; omega)
  have y : u*(m-1) ≤ r*(m-1)+(m-1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by unfold u r; omega)
  have h := Copies.pair_bound (s.labels A) (fun z => v.source (A.target z))
    A.restrictD (v.restricted A) hk hl x y v.small
  change m-1+r*(m-1)+u*(m-1)+2*b ≤ 2*n+8 at h
  rw [Nat.add_mul t 1,one_mul,← e,Nat.add_mul]
  omega

theorem oneToMany : OneToMany := by
  constructor
  · exact fun _ _ _ _ _ _ u v w => Copies.from_marker u v w
  exact fun _ _ _ _ m t b _ _ s c q => symbols_converse ⟨m,t,b,s,c,q⟩

end PolylogExtractors.SplitState

end
