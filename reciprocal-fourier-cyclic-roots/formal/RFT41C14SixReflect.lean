module

public import RFT41C14SixMarkedPair

public section

/- For the (3,3) input, eliminate the marked scalar in literal10. Strict opposite pairs are
proved on *both* actual bits. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N : Finset I} {h a b i j k : I}

/-- Triple consisting of the centre and two distinct points reflected through it. -/
@[expose] def StrictPair (Y : Finset I) (h : I) : Prop :=
  ∃ x y : I, Y={h,x,y} ∧ x≠h ∧ y≠h ∧ x≠y ∧ x+y=2*h

theorem strict_scalar (hp : IsPrimitiveRoot ψ 7)
    (both : X ∩ Y={h}) (y3 : Y.card=3)
    (fr : Five.Frame (X ∪ Y) M a b i j k)
    (s : a+b=2*h) (t : i+j=2*k) :
    marked ψ Y h (Five.gen ψ a b k i j k) i =
    marked ψ Y h (Five.gen ψ a b k i j k) j ↔ StrictPair Y h := by
  have ah : a ∈ (X ∪ Y)ᶜ := by rw [fr.holes]; simp
  have bh : b ∈ (X ∪ Y)ᶜ := by rw [fr.holes]; simp
  have ya : a ∉ Y := fun e => Finset.mem_compl.mp ah (Finset.mem_union.mpr (.inr e))
  have yb : b ∉ Y := fun e => Finset.mem_compl.mp bh (Finset.mem_union.mpr (.inr e))
  constructor
  · intro eq
    have hy := (at_joint both).2
    have two : (Y.erase h).card=2 := by rw [Finset.card_erase_of_mem hy,y3]
    obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp two
    have xh := (Finset.mem_erase.mp (show x ∈ Y.erase h by rw [pair]; simp)).1
    have yh := (Finset.mem_erase.mp (show y ∈ Y.erase h by rw [pair]; simp)).1
    have ep : Y={h,x,y} := by rw [← pair,Finset.insert_erase hy]
    exact ⟨x,y,ep,xh,yh,xy,(marked_pair hp s t fr.ik ya yb ep xh yh xy).mp eq⟩
  · rintro ⟨x,y,ep,xh,yh,xy,opp⟩
    exact (marked_pair hp s t fr.ik ya yb ep xh yh xy).mpr opp

theorem aligned_strict (hq : IsPrimitiveRoot q 14)
    (both : X ∩ Y={h}) (y3 : Y.card=3) (dim : (X ∪ Y).card=M.card+1)
    (fr : Five.Frame (X ∪ Y) M a b i j k) :
    Signed (-q) X Y M {i,j} ↔ a+b=2*h ∧ i+j=2*k ∧ StrictPair Y h := by
  rw [two_missing hq both dim fr]
  constructor
  · rintro ⟨s,t,c⟩
    exact ⟨s,t,(strict_scalar (seven_root hq) both y3 fr s t).mp c⟩
  · rintro ⟨s,t,opp⟩
    exact ⟨s,t,(strict_scalar (seven_root hq) both y3 fr s t).mpr opp⟩

/-- Reflected triples about the overlap and centred pairs of missing positions. -/
@[expose] def Reflected10 (X Y M N : Finset I) : Prop :=
  ∃ h a b i j k : I, X ∩ Y={h} ∧ N={i,j} ∧ (M ∪ N)ᶜ={k} ∧
    Five.Frame (X ∪ Y) M a b i j k ∧ a+b=2*h ∧ i+j=2*k ∧
      StrictPair X h ∧ StrictPair Y h

theorem reflect10 (hq : IsPrimitiveRoot q 14) (x3 : X.card=3) (y3 : Y.card=3)
    (u1 : (X ∩ Y).card=1) (m4 : M.card=4) (n2 : N.card=2)
    (apart : Disjoint M N) :
    Aligned (-q) X Y M N ↔ Reflected10 X Y M N := by
  have six : X.card+Y.card=6 := by rw [x3,y3]
  have dim : (X ∪ Y).card=M.card+1 := by rw [single_union six u1,m4]
  constructor
  · intro yes
    have sol := (one_zero hq six u1 m4 n2 apart).mpr yes
    obtain ⟨h,a,b,i,j,k,both,pair,last,fr,s,t,score⟩ := yes
    have oy := (strict_scalar (seven_root hq) both y3 fr s t).mp score
    rw [pair] at sol
    have flip := flip_rows _ _ _ _ _ sol
    have joint : Y ∩ X={h} := by rw [Finset.inter_comm,both]
    have size : (Y ∪ X).card=M.card+1 := by rw [Finset.union_comm,dim]
    have rev : Five.Frame (Y ∪ X) M a b i j k := by rw [Finset.union_comm]; exact fr
    have ox := ((aligned_strict hq joint x3 size rev).mp flip).2.2
    exact ⟨h,a,b,i,j,k,both,pair,last,fr,s,t,ox,oy⟩
  · rintro ⟨h,a,b,i,j,k,both,pair,last,fr,s,t,_,oy⟩
    exact ⟨h,a,b,i,j,k,both,pair,last,fr,s,t,
      (strict_scalar (seven_root hq) both y3 fr s t).mpr oy⟩

theorem literal_reflect10 (hq : IsPrimitiveRoot q 14) {U V : Side} (r e : Bool)
    (x3 : (keys U r).card = 3) (y3 : (keys U (!r)).card = 3)
    (u1 : (keys U r ∩ keys U (!r)).card = 1)
    (m4 : (keys V e).card = 4) (n2 : (keys V (!e)).card = 2)
    (apart : Disjoint (keys V e) (keys V (!e))) :
    actual q (U,V) < U.card ↔
      Reflected10 (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) := by
  have six : (keys U r).card + (keys U (!r)).card = 6 := by rw [x3,y3]
  rw [literal10 hq r e six u1 m4 n2 apart,reflect10 hq x3 y3 u1 m4 n2 apart]

end RF.T41.Fourteen.Rows.Six
