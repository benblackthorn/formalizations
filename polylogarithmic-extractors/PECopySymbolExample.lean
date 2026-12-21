module

public import PEConcreteFamily
import PECodecRandomBatch
import PECopySymbolEnd

public section
noncomputable section

/-! # A four-report code with a message-independent simulator -/

section

open Classical Finset
namespace PolylogExtractors.SplitState

open Concrete

/-- Obtain honest encoding laws first, apply the marker implication, then
specialize the converse to the resulting copy-or-symbol comparison. -/
theorem oneToMany_applied :
    ∃ t : ℕ, t = 4 ∧ (∀ m b N : ℕ, 2 ≤ m → 4 ≤ b →
    ∃ n : ℕ, N ≤ n ∧ ∃ (E : Encoder n m (2*n-m)) (D : Decoder n m),
      ManyWorks ⟨n,m,0,b⟩ false t E D ∧ CorrectLaw E D ∧
      (∀ r : Word m, CopySymbols t (encoded E) (fun s => (D s).getD r) (1/(2:ℝ)^b)) ∧
      (t+1)*(m-1)+2*b ≤ 2*n+8) := by
  obtain ⟨u,v⟩ := SplitState.oneToMany
  refine ⟨4,rfl,?_⟩
  intro m b N hm hb
  obtain ⟨n,s,x,_,_⟩ := admissible 1 1 1 (batchSlack 4) (N+1) hm (le_refl 2) (by omega : 2 ≤ b)
    (by decide : 2 ≤ 4)
  obtain ⟨_,_,_,_,_,r,w⟩ := x
  dsimp only at r w
  obtain ⟨E,D,y⟩ := SplitState.randomBatch 4 (by decide) ⟨n,m,0,b⟩
    (by change 1 ≤ n;omega) (by change 1 ≤ m;omega)
    (by change 1 ≤ b;omega) (by dsimp;omega) (by dsimp;omega)
  have c : CorrectLaw E D := correct y.2.1
  have g := u n m 4 b (encoded E) D c.1 c.2 y.2.2
  refine ⟨n,by omega,E,D,y,c,g,v n m 4 b hm (by decide) hb _ _ c.1 ?_ (g 0)⟩
  intro z s e
  rw [c.2 z s e]
  rfl

end PolylogExtractors.SplitState

end
