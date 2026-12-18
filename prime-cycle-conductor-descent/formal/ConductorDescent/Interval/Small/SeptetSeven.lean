module

public import ConductorDescent.Interval.Small.SeptetLastLag
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.Interval.Small.SeptetNoHeptagon
import ConductorDescent.SmallNorm.Six
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.SignedRows

/-!
# No pair at order seven when three is the least prime
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


theorem no_pentagons (ko : Odd k) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) (l : Row k A) (b : Row k B)
    (h : Pattern k 5 A B) : False := by
  have ha : IsRow k A := pair.1
  have hb : IsRow k B := pair.2.1
  obtain ⟨m,lay,pm⟩ := pentagon_layer ko.pos n pair l b h
  obtain ⟨r,rfl⟩ := lay.1
  have eight := all_eight ko.pos n pair l b h lay pm
  have off : Twelve (3*r) A B := fun _ => twelve ko.pos n ha hb h lay pm eight
  obtain ⟨u,v⟩ := two_splits ko.pos n l b lay pm (sum_eight ko.pos n ha hb eight) off
  exact no_splits ko n ha hb h lay u v off (reflected ko.pos ha hb lay pm eight h)

/-- No restriction on the larger primes or their exponents is needed. -/
theorem exclude (ko : Odd k) (least : 3 = k.minFac) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) : False := by
  have nz := nonzero_through_seven ko least n.le pair
  have other := nonzero_through_seven ko least n.le (swap_pair pair)
  obtain ⟨_,_,_,_,p,sa,sb⟩ := signed_pair ko pair nz other
  have l := row ko least n p.1 sa
  have r := row ko least n p.2.1 sb
  rcases uniform ko least n p l r with h|h
  · exact no_pentagons ko n p l r h
  exact no_heptagon ko.pos (least.symm ▸ Nat.minFac_dvd _) n p l r h

theorem seven (ko : Odd k) (least : 3 = k.minFac) (n : Fintype.card G = 7) :
    (legendrePairs k G).Nonempty → Assembly.Result k 3 G := by
  rintro ⟨⟨a,b⟩,pair⟩
  exact (exclude ko least n pair).elim

end ConductorDescent.Interval.Small.Septet
