module

public import Cyc22TwelvePairIndex
public import Cyc22SquareKeys

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (pair_size Row Pairs)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (opp opp_ne)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (material slices by_keys fork)

/-- The two fifth-power levels centered at an original key. -/
@[expose] def level (a s : K) : Finset K :=
  Finset.univ.filter fun x => (x-a)^5 = s

theorem level_iff {a s x : K} : x ∈ level a s ↔ (x-a)^5 = s := by
  simp [level]

theorem level_size (a : K) {s : K} (hs : s = 1 ∨ s = -1) :
    (level a s).card = 5 := by
  have count : ∀ x : K, (level x 1).card = 5 ∧ (level x (-1)).card = 5 := by
    decide +kernel
  rcases hs with rfl | rfl
  · exact (count a).1
  · exact (count a).2

theorem different {a : K} (ha : a ≠ 0) : a ≠ -a := by
  have h : ∀ x : K, x ≠ 0 → x ≠ -x := by decide +kernel
  exact h a ha

/-- The last mask pairs opposite fifth powers around the two minority keys. -/
@[expose] def across (a b : K) : Finset K :=
  Finset.univ.filter fun x => (x-a)^5 = -(x-b)^5

theorem across_iff {a b x : K} : x ∈ across a b ↔ (x-a)^5 = -(x-b)^5 := by
  simp [across]

/-- Allowed omissions from a signed level or the set across two endpoints. -/
@[expose] def Allowed (p : Pairs) (Z : Finset K) : Prop :=
  ∃ a b : K, a ≠ b ∧ p.val = {a,b} ∧
    ((∃ s : K, (s = 1 ∨ s = -1) ∧ Z = level a s) ∨ Z = across a b)

/-- Row sites with the given omissions on one parity and a pair on the other. -/
@[expose] def shell (r : Row) (Z : Finset K) : Shore :=
  material fun e => if e = r.1 then Zᶜ else r.2.val

theorem shell_long (r : Row) (Z : Finset K) : keys (shell r Z) r.1 = Zᶜ := by
  rw [shell, slices, ite_eq_left rfl]

theorem shell_short (r : Row) (Z : Finset K) :
    keys (shell r Z) (opp r.1) = r.2.val := by
  rw [shell, slices, ite_eq_right (opp_ne r.1)]

theorem shell_restore {r : Row} {U : Shore} (h : keys U (opp r.1) = r.2.val) :
    shell r (keys U r.1)ᶜ = U := by
  apply by_keys
  intro e
  rcases fork e r.1 with he | he
  · rw [he,shell_long,compl_compl]
  · rw [he,shell_short,h]

theorem oriented_sizes (U : Shore) (e : Fin 2) :
    (keys U e).card + (keys U (opp e)).card = U.card ∧
    max (keys U e).card (keys U (opp e)).card = majority U ∧
    (keys U e ∩ keys U (opp e)).card = doubles U := by
  have h0 : opp 0 = 1 := (bits (opp 0)).resolve_left (opp_ne 0)
  have h1 : opp 1 = 0 := (bits (opp 1)).resolve_right (opp_ne 1)
  rcases bits e with rfl | rfl
  · rw [h0]
    exact ⟨key_total U,key_majority U,key_inter U⟩
  · rw [h1, Nat.add_comm, max_comm, Finset.inter_comm]
    exact ⟨key_total U,key_majority U,key_inter U⟩

theorem long_size {Z : Finset K} (hz : Z.card = 5) : (Zᶜ).card = 6 := by
  have h : Fintype.card K = 11 := ZMod.card 11
  rw [Finset.card_compl,h,hz]

theorem shell_read (r : Row) {Z : Finset K} (hz : Z.card = 5) :
    (shell r Z).card = 8 ∧ majority (shell r Z) = 6 ∧
    doubles (shell r Z) = (Zᶜ ∩ r.2.val).card := by
  have e := oriented_sizes (shell r Z) r.1
  rw [shell_long, shell_short, long_size hz, pair_size] at e
  exact ⟨e.1.symm,e.2.1.symm,e.2.2.symm⟩

theorem shell_injective {r s : Row} {Z W : Finset K} (hz : Z.card = 5)
    (h : shell r Z = shell s W) : r = s ∧ Z = W := by
  have he : r.1 = s.1 := by
    rcases fork r.1 s.1 with he | he
    · exact he
    · have h6 : (keys (shell r Z) r.1).card = 6 := by
        rw [shell_long, long_size hz]
      rw [h,he,shell_short,pair_size] at h6
      omega
  have hp : r.2.val = s.2.val := by rw [← shell_short r Z, h, he, shell_short]
  have hw : Zᶜ = Wᶜ := by rw [← shell_long r Z,h,he,shell_long]
  refine ⟨Prod.ext he (Subtype.ext hp),?_⟩
  simpa only [compl_compl] using congrArg (fun J : Finset K => Jᶜ) hw

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

end
