module

public import Cyc22PaleyBandSixUpperDivision
public import Cyc22PaleyBandSixUpperThreeWays
public import Cyc22PaleyBandSixUpperPolys
public import Cyc22PaleyBandSixBalancedCost
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Return

attribute [local irreducible] children oddPairs Cubic.family cut

variable {U V : Shore} {q : C22ProjectiveRoot}

/-- Same q, same two physical masks. The coefficients discharged in
the jet branches are necessary only; the converse uses the old complex
row or deletion witnesses, not a finite-field lift. -/
theorem four_part (q : C22ProjectiveRoot) (U V : Shore) :
    (U,V) ∈ live q ∧ majority U = 4 ↔ FourPart U V := by
  constructor
  · rintro ⟨h,hu⟩
    have e := Gate.physical_column h hu
    obtain ⟨s,k,i,t,M,P,N,hU,hV,hm,hp,hn,hd,g⟩ := chamber_four h hu
    obtain ⟨m,a,b,c,f,w,hx,law⟩ := ready_four hm g
    subst U
    rcases Reduce.alternatives hm hp hn hd hx law with h₁|⟨h₂,p,n⟩|⟨h₃,y⟩
    · exact shell_part s i t hm h₁ e hu
    · subst V
      have hc := axial_columns k (inv_ne_zero (four_ray_ne i)) hd p n
      refine .inr (.inl ?_)
      rw [oddPairs,Finset.mem_product]
      exact ⟨brace_row s i t hm h₂,hc⟩
    · subst V
      have hc := long_columns k (inv_ne_zero (four_ray_ne i)) y
      refine .inl ⟨?_,hu⟩
      rw [children,mem_shadowProduct]
      exact ⟨long_row s i t hm h₃,hc⟩
  · rintro (⟨hc,hu⟩|ho|hf)
    · exact ⟨child_sub q hc,hu⟩
    · have e := (odd_read q ho).1
      rw [oddPairs,Finset.mem_product,Finset.mem_image] at ho
      obtain ⟨⟨r,_,rfl⟩,_⟩ := ho
      exact ⟨e,(brace_data r).2⟩
    · rw [Cubic.family,Finset.mem_product,Finset.mem_image,
        Cubic.newColumns,Finset.mem_sdiff] at hf
      obtain ⟨⟨r,_,rfl⟩,hv,_⟩ := hf
      exact ⟨Cubic.all_positive q r hv,(Cubic.row_stats r).2⟩

theorem remaining_five (h : (U,V) ∈ Balanced.remaining q) :
    (U,V) ∈ live q ∧ majority U = 5 ∧ (majority V = 4 ∨ majority V = 3) := by
  rw [Balanced.remaining,Finset.mem_sdiff,Cubic.remaining,Finset.mem_sdiff,
    Residues.remaining,Finset.mem_sdiff,Skew.afterSkew,Finset.mem_sdiff,
    outside,Finset.mem_sdiff] at h
  obtain ⟨⟨⟨⟨⟨hl,ha⟩,_⟩,_⟩,hf⟩,_⟩ := h
  obtain ⟨hu,hv,hw,_⟩ := live_iff.mp hl
  rcases (visit_shape hu hv hw).2 with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,_,_⟩
  · exact ⟨hl,a,.inl b⟩
  · exact ⟨hl,a,.inr b⟩
  rw [accounted,Finset.mem_union,Finset.mem_union] at ha
  rcases (four_part q U V).mp ⟨hl,a⟩ with ⟨hc,_⟩|ho|hg
  · exact (ha (.inl hc)).elim
  · exact (ha (.inr (.inr ho))).elim
  · exact (hf hg).elim

end Return

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
