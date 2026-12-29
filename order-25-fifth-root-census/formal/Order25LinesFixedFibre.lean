module

public import Order25LinesStatement
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.Prod

/-! Split a fixed fibre into contributions from fixed representatives and the kernel. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

theorem product_size {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (e : A × B ≃ C × D) : Nat.card A * Nat.card B = Nat.card C * Nat.card D := by
  simp only [Nat.card_eq_fintype_card,← Fintype.card_prod]
  exact Fintype.card_congr e

section

variable {A X Y : Type} [AddCommGroup A] [Module F A]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- The vectors unchanged by the linear map T. -/
abbrev Held (T : A →ₗ[F] A) := {a : A // T a = a}
/-- The fixed vectors of T that also lie in the kernel of D. -/
abbrev Silent (T : A →ₗ[F] A) (D : A →ₗ[F] X) :=
  {a : A // T a = a ∧ D a = 0}

/-- The fibre is read on fixed representatives. Neither freeness of
    the gauge nor injectivity of its parameterization is required. -/
theorem split_fibre [Fintype A] [Fintype X] [Fintype Y]
    (T : A →ₗ[F] A) (U : X →ₗ[F] X) (V : Y →ₗ[F] Y)
    (D : A →ₗ[F] X) (P : X →ₗ[F] Y)
    (zero : ∀ a, P (D a) = 0)
    (mapD : ∀ a, T a = a → U (D a) = D a)
    (mapP : ∀ x, U x = x → V (P x) = P x)
    (lift : ∀ y, V y = y → ∃ x, U x = x ∧ P x = y)
    (fill : ∀ x, U x = x → P x = 0 → ∃ a, T a = a ∧ D a = x) :
    Nat.card (Held U) * Nat.card (Silent T D) =
      Nat.card (Held V) * Nat.card (Held T) := by
  let key : Held U → Held V := fun x => ⟨P x.val,mapP x.val x.property⟩
  let s (y : Held V) := Classical.choose (lift y.val y.property)
  have hs (y : Held V) : U (s y) = s y ∧ P (s y) = y.val :=
    Classical.choose_spec (lift y.val y.property)
  have displace (x : Held U) : ∃ a, T a = a ∧ D a = x.val - s (key x) := by
    apply fill
    · rw [map_sub,x.property,(hs _).1]
    · rw [map_sub,(hs _).2]
      exact sub_self _
  let c (x : Held U) := Classical.choose (displace x)
  have hc (x : Held U) : T (c x) = c x ∧ D (c x) = x.val - s (key x) :=
    Classical.choose_spec (displace x)
  let send : Held U × Silent T D → Held V × Held T := fun z =>
    (key z.1,⟨c z.1+z.2.val,by rw [map_add,(hc _).1,z.2.property.1]⟩)
  have image (x : Held U) (w : Silent T D) :
      D (send (x,w)).2.val = x.val - s (key x) := by
    change D (c x+w.val) = _
    rw [map_add,w.property.2,add_zero,(hc x).2]
  have bij : Function.Bijective send := by
    constructor
    · rintro ⟨x,w⟩ ⟨y,v⟩ h
      have hk : key x = key y := congrArg Prod.fst h
      have he : D (send (x,w)).2.val = D (send (y,v)).2.val :=
        congrArg (fun t : Held V × Held T => D t.2.val) h
      rw [image,image,hk] at he
      have hxy : x = y := by
        apply Subtype.ext
        simpa only [sub_add_cancel] using congrArg (fun a => a + s (key y)) he
      subst y
      have hv : c x + w.val = c x + v.val :=
        congrArg (fun t : Held V × Held T => t.2.val) h
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hv))
    · rintro ⟨y,a⟩
      let x : Held U := ⟨D a.val + s y,by
        rw [map_add,mapD a.val a.property,(hs y).1]⟩
      have hk : key x = y := by
        apply Subtype.ext
        change P (D a.val + s y) = y.val
        rw [map_add,zero,(hs y).2,zero_add]
      have hd := (hc x).2
      rw [hk] at hd
      change D (c x) = (D a.val + s y) - s y at hd
      rw [add_sub_cancel_right] at hd
      let w : Silent T D := ⟨a.val - c x,by
        constructor
        · rw [map_sub,a.property,(hc x).1]
        · rw [map_sub,hd,sub_self]⟩
      refine ⟨(x,w),Prod.ext hk (Subtype.ext ?_)⟩
      change c x + (a.val - c x) = a.val
      rw [add_comm,sub_add_cancel]
  exact product_size (Equiv.ofBijective send bij)

end

end LegendrePairs.Order25.Lines.Orbit.Tame
