module

public import BHP9HexScore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

public section

namespace BHP9.Hexagon

/- n counts both signs of z^k; g counts positive copies minus negative copies. -/
/-- A bin of size `n` with signed sum `g` admits counts for the two signs. -/
@[expose] def Bin (n g : ℤ) : Prop := ∃ p m : ℤ, 0 ≤ p ∧ 0 ≤ m ∧ n = p+m ∧ g = p-m

theorem Bin.nonneg {n g : ℤ} (b : Bin n g) : 0 ≤ n := by
  obtain ⟨p,m,hp,hm,h,k⟩ := b
  omega

private theorem clean {a c e x y z : ℤ}
    (ha : Bin a x) (hc : Bin c y) (he : Bin e z)
    (t : 1 ≤ a → 1 ≤ c → 1 ≤ e → False) (h : x = z) (k : x = -y) :
    (a = 0 ∨ 2 ≤ a) ∧ (c = 0 ∨ 2 ≤ c) ∧ (e = 0 ∨ 2 ≤ e) := by
  obtain ⟨ap,am,ha₁,ha₂,ha₃,ha₄⟩ := ha
  obtain ⟨cp,cm,hc₁,hc₂,hc₃,hc₄⟩ := hc
  obtain ⟨ep,em,he₁,he₂,he₃,he₄⟩ := he
  have hz : x = 0 := by
    by_contra ne
    exact t (by omega) (by omega) (by omega)
  omega

private theorem zero_pair {a b : ℤ} (ha : a = 0 ∨ 2 ≤ a) (hb : b = 0 ∨ 2 ≤ b)
    (h : 2 ≤ a → 2 ≤ b → False) : a = 0 ∨ b = 0 := by
  rcases ha with ha|ha
  · exact Or.inl ha
  rcases hb with hb|hb
  · exact Or.inr hb
  exact (h ha hb).elim

private theorem cover (n : Fin 6 → ℤ)
    (ac : n 0=0 ∨ n 2=0) (bd : n 1=0 ∨ n 3=0)
    (ce : n 2=0 ∨ n 4=0) (df : n 3=0 ∨ n 5=0)
    (ea : n 4=0 ∨ n 0=0) (fb : n 5=0 ∨ n 1=0)
    (ad : n 0=0 ∨ n 3=0) (be : n 1=0 ∨ n 4=0)
    (cf : n 2=0 ∨ n 5=0) :
    ∃ k : Fin 6, ∀ l, n l ≠ 0 → l = k ∨ l = k+1 := by
  by_cases a : n 0 = 0
  · by_cases b : n 1 = 0
    · by_cases c : n 2 = 0
      · rcases df with d|f
        · refine ⟨4, ?_⟩
          intro l ne
          fin_cases l <;> first
            | decide
            | exact (ne a).elim
            | exact (ne b).elim
            | exact (ne c).elim
            | exact (ne d).elim
        · refine ⟨3, ?_⟩
          intro l ne
          fin_cases l <;> first
            | decide
            | exact (ne a).elim
            | exact (ne b).elim
            | exact (ne c).elim
            | exact (ne f).elim
      · have e := ce.resolve_left c
        have f := cf.resolve_left c
        refine ⟨2, ?_⟩
        intro l ne
        fin_cases l <;> first
          | decide
          | exact (ne a).elim
          | exact (ne b).elim
          | exact (ne e).elim
          | exact (ne f).elim
    · have d := bd.resolve_left b
      have e := be.resolve_left b
      have f := fb.resolve_right b
      refine ⟨1, ?_⟩
      intro l ne
      fin_cases l <;> first
        | decide
        | exact (ne a).elim
        | exact (ne d).elim
        | exact (ne e).elim
        | exact (ne f).elim
  · have c := ac.resolve_left a
    have d := ad.resolve_left a
    have e := ea.resolve_right a
    rcases fb with f|b
    · refine ⟨0, ?_⟩
      intro l ne
      fin_cases l <;> first
        | decide
        | exact (ne c).elim
        | exact (ne d).elim
        | exact (ne e).elim
        | exact (ne f).elim
    · refine ⟨5, ?_⟩
      intro l ne
      fin_cases l <;> first
        | decide
        | exact (ne b).elim
        | exact (ne c).elim
        | exact (ne d).elim
        | exact (ne e).elim

theorem neighbours (n g : Fin 6 → ℤ) (bins : ∀ j, Bin (n j) (g j))
    (zero : g 0=g 4 ∧ g 0= -g 2 ∧ g 1=g 5 ∧ g 1= -g 3)
    (total : n 0+n 1+n 2+n 3+n 4+n 5=6)
    (high : 16 < score (n 0) (n 1) (n 2) (n 3) (n 4) (n 5)) :
    ∃ k : Fin 6, ∀ l, n l ≠ 0 → l = k ∨ l = k+1 := by
  have h (i : Fin 6) := (bins i).nonneg
  have A := excluded (a := n 0) (h 1) (h 2) (h 3) (h 4) (h 5) total high
  have t := high
  rw [← turn] at t
  have B := excluded (a := n 1) (h 2) (h 3) (h 4) (h 5) (h 0) (by omega) t
  rw [← turn] at t
  have C := excluded (a := n 2) (h 3) (h 4) (h 5) (h 0) (h 1) (by omega) t
  rw [← turn] at t
  have D := excluded (a := n 3) (h 4) (h 5) (h 0) (h 1) (h 2) (by omega) t
  rw [← turn] at t
  have E := excluded (a := n 4) (h 5) (h 0) (h 1) (h 2) (h 3) (by omega) t
  rw [← turn] at t
  have F := excluded (a := n 5) (h 0) (h 1) (h 2) (h 3) (h 4) (by omega) t
  obtain ⟨a,c,e⟩ := clean (bins 0) (bins 2) (bins 4) A.1 zero.1 zero.2.1
  obtain ⟨b,d,f⟩ := clean (bins 1) (bins 3) (bins 5) B.1 zero.2.2.1 zero.2.2.2
  exact cover n (zero_pair a c A.2.1) (zero_pair b d B.2.1)
    (zero_pair c e C.2.1) (zero_pair d f D.2.1)
    (zero_pair e a E.2.1) (zero_pair f b F.2.1)
    (zero_pair a d A.2.2) (zero_pair b e B.2.2) (zero_pair c f C.2.2)

end BHP9.Hexagon
