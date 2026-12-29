module

public import RFT31NamedRelation
import RFT31EligibleRoot
import RFT31NineCompose
import RFT31NineReverse
import RFT31NineRotations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

theorem ternaryBand (k : Index) :
    (∃ i, ReaderSame (ternary i) (key k)) ↔ k.val < 32 := by
  constructor
  · rintro ⟨i, hi⟩
    have e := (all_listed_sources.2.1 (.ternary i) k).mp hi
    have h : i.val = k.val := congrArg Fin.val e
    omega
  · intro hk
    refine ⟨⟨k.val,hk⟩, (all_listed_sources.2.1 (.ternary ⟨k.val,hk⟩) k).mpr ?_⟩
    exact Fin.ext rfl

theorem circleBand (k : Index) :
    (∃ p u, ReaderSame (specialization p u) (key k)) ↔
      32 ≤ k.val ∧ k.val < 48 := by
  constructor
  · rintro ⟨p,u,h⟩
    have e := (all_listed_sources.2.1 (.circle p u) k).mp h
    rw [← e]
    exact all_listed_sources.1.2.2.2.1 p u
  · intro hk
    have hi := all_listed_sources.1.2.1 k
    have hm := firstRead k
    generalize firstInput k = r at hi hm
    cases r with
    | ternary i =>
      have eq : i.val = k.val := congrArg Fin.val hi
      omega
    | circle p u => exact ⟨p,u,hm⟩
    | rigid =>
      have eq : 48 = k.val := congrArg Fin.val hi
      omega

theorem rigidBand (k : Index) :
    ReaderSame rigid (key k) ↔ k.val = 48 := by
  constructor
  · intro hr
    have h := (all_listed_sources.2.1 .rigid k).mp hr
    exact congrArg Fin.val h.symm
  · intro h
    exact (all_listed_sources.2.1 .rigid k).mpr (Fin.ext h.symm)

theorem phaseImage {x y : Pair} (hp : ∀ b, Primitive (x b)) (h : ReaderSame x y)
    (b : Bool) : Primitive (y b) := by
  obtain ⟨g, hg, rfl⟩ := (rotations x y).mp h
  obtain ⟨j, hj⟩ := hp (toggle g.swap b)
  refine ⟨orient (g.reverse b) g.time⁻¹ * (j - g.shift b), ?_⟩
  unfold act
  rw [← mul_assoc, orient_cancel _ hg.1, one_mul, sub_add_cancel]
  exact (orient_unit _ hg.2).mul hj

theorem primitiveBand (k : Index) (b : Bool) :
    Primitive (key k b) ↔ 32 ≤ k.val := by
  obtain ⟨_,_,_,_,_,_,_,ht,hc,hr⟩ := all_listed_sources.1
  constructor
  · intro hp
    by_contra h
    have hl : k.val < 32 := Nat.lt_of_not_ge h
    have he : key k = ternary ⟨k.val,hl⟩ := by
      unfold key
      rw [dite_eq_left hl]
    rw [he] at hp
    obtain ⟨j, hj⟩ := hp
    exact ht _ b j hj
  · intro h
    by_cases e : k.val < 48
    · obtain ⟨p,u,hp⟩ := (circleBand k).mpr ⟨h,e⟩
      exact phaseImage (hc p u) hp b
    · exact phaseImage hr ((rigidBand k).mpr (by omega)) b

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
