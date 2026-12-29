module

public import RFT41C14BoundaryCycles

public section

/- A normalized test still contains both forbidden labelled values.
   The key order is (double key, missing key) = (0,1). -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Support signs, moment cancellations and two-wave representations in normalized coordinates. -/
structure Trap (q : ℂ) (p a n b y z : K) (F G A B : Slice) : Prop where
  apartP : a ≠ 0
  apartN : b ≠ 0
  y0 : y ≠ 0
  y1 : y ≠ 1
  z0 : z ≠ 0
  z1 : z ≠ 1
  yz : y ≠ z
  present : F 0 + G 0 ≠ 0
  outside : A 1 - B 1 ≠ 0
  right : ∃ C : ℂ, C ≠ 0 ∧ ∀ t, F t = C * fan q (-p) a (t-1)
  left : ∃ D : ℂ, ∀ t, B t = D * fan q n b t
  pos : momentAt q (n+b) G = 0
  neg : momentAt q (n-b) G = 0
  back : momentAt q (-(p+a)) A = 0
  columns : ∀ t, t ≠ 0 → G t = (stripe {y,z} t:ℂ)*F t
  rows : ∀ t, t ≠ 1 → -A t = (stripe {y,z} t:ℂ)*B t

variable {p a n b y z : K} {F G A B : Slice}

theorem Trap.necessary (h : Trap q p a n b y z F G A B) :
    spikes q {y,z} p a n b = 0 := by
  obtain ⟨C,hc,r⟩ := h.right
  have zero : C * spikes q {y,z} p a n b = 0 := by
    calc
      _ = momentAt q (n+b) G - momentAt q (n-b) G := by
        rw [spikes,Finset.mul_sum,momentAt,momentAt,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        by_cases e : t = 0
        · simp [e,fan,ψ_zero]
        rw [h.columns t e,r t]
        unfold fan
        ring
      _ = 0 := by rw [h.pos,h.neg,sub_zero]
  exact (mul_eq_zero.mp zero).resolve_left hc

theorem Trap.impossible (h : Trap q p a n b y z F G A B)
    (hq : IsPrimitiveRoot q 14) : False := by
  obtain ⟨np,which⟩ := ratios hq p a n b y z h.apartP h.apartN h.y0 h.y1 h.z0 h.z1
    h.yz h.necessary
  subst n
  rcases which with ⟨site,two⟩|⟨site,three⟩
  · obtain ⟨D,d⟩ := h.left
    have law := h.rows
    rw [site] at law
    apply h.outside
    rcases two with rfl|rfl
    · exact ratio_two hq p a h.apartP D A B d law h.back
    · refine ratio_two hq p a h.apartP (-D) A B ?_ law h.back
      intro t
      rw [d,fan,fan,sub_neg_eq_add,← sub_eq_add_neg]
      ring
  · obtain ⟨C,_,c⟩ := h.right
    have law := h.columns
    rw [site] at law
    have z : momentAt q (p+3*a) G = 0 := by
      rcases three with rfl|rfl
      · exact h.pos
      · simpa only [sub_neg_eq_add] using h.neg
    exact h.present (ratio_three hq p a h.apartP C F G c law z)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
