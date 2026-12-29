module

public import Cyc22TwelveEightPlacements

/-! Both marks and all original ordered keys decode uniquely. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

attribute [local irreducible] tickets blocks

theorem encode_injective : Set.InjOn encode (↑tickets : Set Ticket) := by
  rintro ⟨⟨⟨t, δ⟩, C⟩, b, h, ε⟩ hit ⟨⟨⟨u, γ⟩, D⟩, d, k, η⟩ other eq
  obtain ⟨a, n⟩ := legal.mp hit
  obtain ⟨a', _⟩ := legal.mp other
  have rows : Plane.placed b Cᶜ {t} = Plane.placed d Dᶜ {u} := congrArg Prod.fst eq
  have cols : Plane.columns h ε = Plane.columns k η := congrArg Prod.snd eq
  have sz : (Cᶜ).card = 8 := by
    rw [Finset.card_compl, ZMod.card, n]
  obtain ⟨eb, et, ec⟩ := read_rows sz rows
  have cd : C = D := by
    simpa only [compl_compl] using congrArg (fun s : Keys => sᶜ) ec
  obtain ⟨eh, ee⟩ := Plane.columns_unique cols
  subst u
  subst D
  have marks := read_mark n a a'
  subst γ
  subst d
  subst k
  subst η
  rfl

theorem represented (q : C22ProjectiveRoot) : tickets.image encode = branch q 8 0 := by
  ext p
  constructor
  · intro m
    obtain ⟨⟨⟨⟨t, δ⟩, C⟩, b, h, ε⟩, hit, rfl⟩ := Finset.mem_image.mp m
    obtain ⟨a, n⟩ := legal.mp hit
    have hc : (Cᶜ)ᶜ = C := compl_compl C
    exact positive (δ := δ) q (Plane.placement b Cᶜ {t}) (by rw [hc, n])
      (by rw [hc]; exact a) h ε
  · intro m
    obtain ⟨U, V⟩ := p
    obtain ⟨t, h, δ, ε, X, o, n, a, e⟩ := recover m
    obtain ⟨b, p⟩ := Plane.placed_exists o
    refine Finset.mem_image.mpr
      ⟨(⟨(t, δ), Xᶜ⟩, b, h, ε), legal.mpr ⟨a, n⟩, ?_⟩
    change (Plane.placed b (Xᶜ)ᶜ {t}, Plane.columns h ε) = (U, V)
    rw [compl_compl, p, e]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
