module

public import Cyc22DigitsLabelCentralFlatJetTwo

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The only selected copies on the negative side have
frequencies u,v and the negative singletons N. At h,k neither
copy is selected. The orientation of each parity is retained. -/
abbrev highSide (h k : F) (N : Keys) : Keys := (insert h (insert k N))ᶜ
/-- Low-side key set obtained by adjoining two marks. -/
abbrev lowSide (u v : F) (N : Keys) : Keys := insert u (insert v N)
/-- Column mask assembled from the high and low sides of the double marking. -/
abbrev duoColumn (c : Bool) (u v h k : F) (N : Keys) :=
  place c (highSide h k N) (lowSide u v N)

/-- Four distinct marked residues outside a key set of size two or three. -/
structure Duo (u v h k : F) (N : Keys) : Prop where
  uv : u ≠ v
  hk : h ≠ k
  uh : u ≠ h
  uk : u ≠ k
  vh : v ≠ h
  vk : v ≠ k
  un : u ∉ N
  vn : v ∉ N
  hn : h ∉ N
  kn : k ∉ N
  low : 2 ≤ N.card
  high : N.card ≤ 3

/-- Channel test using complementary triple sites and both marked column sets. -/
abbrev DuoAt (q : C22ProjectiveRoot) (y t : Labels) (u v h k : F)
    (N : Keys) (A B : Signal) :=
  ChannelsAt q (Sites t)ᶜ (Sites y) (highSide h k N) (lowSide u v N) A B

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot} {y t : Labels} {A B : Signal}

theorem Duo.rev (m : Duo u v h k N) : Duo v u h k N :=
  ⟨m.uv.symm,m.hk,m.vh,m.vk,m.uh,m.uk,m.vn,m.un,m.hn,m.kn,m.low,m.high⟩

theorem Duo.turn (m : Duo u v h k N) : Duo u v k h N :=
  ⟨m.uv,m.hk.symm,m.uk,m.uh,m.vk,m.vh,m.un,m.vn,m.kn,m.hn,m.low,m.high⟩

theorem Duo.flip (m : Duo u v h k N) : Duo h k u v N :=
  ⟨m.hk,m.uv,m.uh.symm,m.vh.symm,m.uk.symm,m.vk.symm,m.hn,m.kn,m.un,m.vn,m.low,m.high⟩

theorem rev_at (w : DuoAt q y t u v h k N A B) : DuoAt q y t v u h k N A B := by
  rw [DuoAt,lowSide,Finset.insert_comm v u N]
  exact w

theorem turn_at (w : DuoAt q y t u v h k N A B) : DuoAt q y t u v k h N A B := by
  rw [DuoAt,highSide,Finset.insert_comm k h N]
  exact w

theorem duo_other (c : Bool) (u v h k : F) (N : Keys) :
    (duoColumn c u v h k N)ᶜ = duoColumn (!c) h k u v N := by
  rw [duoColumn,place_flip,duoColumn,highSide,highSide,compl_compl]

theorem Duo.sizes (m : Duo u v h k N) :
    (highSide h k N).card = 9-N.card ∧ (lowSide u v N).card = 2+N.card := by
  have hl := m.high
  rw [highSide,lowSide,Finset.card_compl,ZMod.card,
    Finset.card_insert_of_notMem (show h ∉ insert k N by simp [m.hk,m.hn]),
    Finset.card_insert_of_notMem m.kn,
    Finset.card_insert_of_notMem (show u ∉ insert v N by simp [m.uv,m.un]),
    Finset.card_insert_of_notMem m.vn]
  omega

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
