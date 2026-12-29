module

public import RFT31NamedRelation
public import RFT31T39Statement
import RFT31EligibleRoot
import RFT31T39Root
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

open NinthFibre CyclicFibre

theorem viaFull {y : Pair} (h : fixedClass y) : allConductors y := by
  intro b ξ hξ
  have hr := h y (readerRefl y) b ξ _ hξ (Complex.isPrimitiveRoot_exp 26 (by decide))
  obtain ⟨h0,_,hm,_,_,_,hf⟩ := hr
  exact ⟨h0,hm,hf⟩

theorem viaGraph {y : Pair} (h : T39Graph.ninthAt y) : allConductors y := by
  intro b ξ hξ
  have hr := h.2.2 b ξ _ hξ (Complex.isPrimitiveRoot_exp 26 (by decide))
  obtain ⟨h0,_,hm,_,_,_,_,_,hc⟩ := hr
  exact ⟨h0,hm,hc.1⟩

theorem byEntry (r : Input) (y : Pair) (h : ReaderSame (entry r) y) :
    allConductors y ∧ (r ≠ .ternary 9 → fixedClass y) := by
  have hf : r ≠ .ternary 9 → fixedClass y := by
    intro hr z hz
    exact (source_finite r hr).2.2 z (readerTrans h hz)
  refine ⟨?_, hf⟩
  classical
  by_cases he : r = .ternary 9
  · subst r
    change ReaderSame (ternary 9) y at h
    rw [← T39Graph.t39_index] at h
    exact viaGraph (T39Graph.exceptional_pair.2.2.1 y h)
  · exact viaFull (hf he)

theorem byKey (k : Index) (y : Pair) (h : ReaderSame (key k) y) :
    allConductors y ∧ (k.val ≠ 9 → fixedClass y) := by
  have hf := byEntry (firstInput k) y (readerTrans (firstRead k) h)
  refine ⟨hf.1, fun hk => hf.2 ?_⟩
  intro he
  have hi := all_listed_sources.1.2.1 k
  rw [he] at hi
  exact hk (congrArg Fin.val hi.symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
