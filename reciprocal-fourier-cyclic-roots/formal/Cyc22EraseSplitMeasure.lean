module

public import Cyc22EraseSplitRelation
public import Cyc22EraseSplitStripe

public section

/- A chosen list of three distinct occupied time keys exhausts
   its short layer. All amplitudes are original complex entries. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem three_set {S : Finset Key} {a b c : F}
    (size : S.card = 3) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : S = {a,b,c} := by
  let T : Finset F := S
  change T.card = 3 at size
  change a ∈ T at ha
  change b ∈ T at hb
  change c ∈ T at hc
  change T = {a,b,c}
  have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨Ne.symm ab,hb⟩
  have hc' : c ∈ (T.erase a).erase b := Finset.mem_erase.mpr
    ⟨Ne.symm bc,Finset.mem_erase.mpr ⟨Ne.symm ac,hc⟩⟩
  have sa := Finset.card_erase_add_one ha
  have sb := Finset.card_erase_add_one hb'
  have sc := Finset.card_erase_add_one hc'
  have e : ((T.erase a).erase b).erase c = ∅ := Finset.card_eq_zero.mp
    (by linarith only [sa,sb,sc,size])
  have sing : (T.erase a).erase b = {c} :=
    (Finset.insert_erase hc').symm.trans (by rw [e]; rfl)
  have pair : T.erase a = {b,c} :=
    (Finset.insert_erase hb').symm.trans (by rw [sing])
  exact (Finset.insert_erase ha).symm.trans (by rw [pair])

theorem three_read (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (d : Bool) (a b c : F) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sites : layer V d = {a,b,c}) (j : F) :
    shortWave q (component x d) j =
      chi q (j*a)*component x d a +
      chi q (j*b)*component x d b + chi q (j*c)*component x d c := by
  let f (i : F) := chi q (j*i)*component x d i
  have e : shortWave q (component x d) j = ∑ i : F, f i := by
    unfold shortWave
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    erw [chi_mul hq]; rfl
  let T : Finset F := layer V d
  change T = {a,b,c} at sites
  have trunc : (∑ i ∈ T, f i) = ∑ i : F, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ out
    unfold f
    rw [on_bit hx d i out,mul_zero]
  rw [e,← trunc,sites,Finset.sum_insert (by simp [ab,ac]),
    Finset.sum_insert (by simp [bc]),Finset.sum_singleton]
  unfold f
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
