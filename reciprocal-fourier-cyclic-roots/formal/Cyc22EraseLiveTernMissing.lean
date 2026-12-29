module

public import Cyc22EraseLiveTernPort

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer tag in_layer component)
open Split.Dyad (chi)
open Deck (Suit Fields)

variable {X Y : Finset G} {q : ℂ} {P R : Three} {I H : Suit} {h w : G → ℂ}

/-- Wave evaluation at the even lift of a residue. -/
@[expose] def lane (q : ℂ) (h : G → ℂ) (y : Key) := wave q h (tag false y)

theorem inverse_lane (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (slots : Fields Y I H) (good : H.Proper) (x : Key) :
    dot H (pack H (lane q h)) (ray (chi q) (-x)) =
      11*(component h false x + component h true x) := by
  rw [on_keys H good]
  calc
    _ = ∑ y : Key, ray (chi q) (-x) y * lane q h y := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ off
      have e : lane q h y = 0 := by
        by_contra nz
        apply off
        erw [← slots.2,in_layer]
        exact (line.2.2.1 _).mp nz
      rw [e,mul_zero]
    _ = _ := by
      have decomp (y : Key) : lane q h y =
          Split.shortWave q (component h false) y + Split.shortWave q (component h true) y := by
        simpa [lane,pairWave] using signal hq h false y
      simp only [decomp,ray,neg_mul,mul_add,Finset.sum_add_distrib,Split.Trace.inverse11 hq]

theorem no_at (line : Lines q X Y h w) {b : Bool} {x : Key}
    (absent : x ∈ layer Xᶜ b) : component h b x = 0 := by
  erw [in_layer,Finset.mem_compl] at absent
  by_contra nz
  exact absent ((line.1 _).mp nz)

theorem missing (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (rows : Rows X P R) (slots : Fields Y I H) (good : H.Proper)
    {x : Key} (absent : x ∈ R.keys) :
    dot H (pack H (lane q h)) (ray (chi q) (-x)) = 0 := by
  erw [← rows.absent,Split.paired,Split.vacant,Finset.mem_inter] at absent
  rw [inverse_lane hq line slots good,no_at line absent.1,no_at line absent.2,
    add_zero,mul_zero]

theorem true_signal (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (slots : Fields Y I H) (apartIH : Disjoint I.keys H.keys) (T : Three) :
    (∑ x ∈ layer X true, component h true x * focus (chi q) T I x) = 0 := by
  let u := chi q
  let v := component h true
  let l := axis u T I
  let f (i : Key) := ∑ x ∈ layer X true, v x * ray u x i
  have eqn (i : Key) (hi : i ∈ I.keys) : f i = 0 := by
    have double : i ∈ Split.paired Y := by
      erw [Split.paired,Split.vacant,Finset.mem_inter,slots.1]
      refine ⟨?_,hi⟩
      have g := Finset.disjoint_left.mp apartIH hi
      erw [← slots.2,bit_compl,Finset.mem_compl] at g
      exact not_not.mp g
    have hit := Split.empty_key hq (Split.present (A := Y) line.1 line.2.2.1) true i double
    erw [component_modes hq (Dihedral.paired line)] at hit
    refine Eq.trans ?_ hit
    refine Finset.sum_congr rfl ?_
    intro j _
    let x : Key := j
    change v x * u (x*i) = u (i*x) * v x
    rw [mul_comm x i,mul_comm]
  have zero : dot I l f = 0 := by
    rw [same_dot I l (v := f) (w := fun _ => 0) eqn]
    simp [dot]
  exact (each_dot I l (ray u) (layer X true) v).symm.trans zero

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
