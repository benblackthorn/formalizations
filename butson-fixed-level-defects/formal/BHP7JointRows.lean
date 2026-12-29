module

public import BHP7RowCheck

public section

/-! Row-local proof combinators for the two joint tickets. No matrix or ticket input. -/

namespace Butson.EightGap.Spin.JointRows

section Chunks

variable {I A : Type} [DecidableEq A]

/-- Compare the two free columns of a radial row. -/
abbrev chunks2 (L R : I → Fin 2 → A) (i : I) : Prop :=
  RowCheck.chunk L R i 0 2 = true

theorem finish2 (L R : I → Fin 2 → A) (i : I) (ok : chunks2 L R i) :
    RowCheck.Prefix L R i 2 := by
  have p0 := RowCheck.start L R i
  exact RowCheck.extend L R i 0 2 p0 ok

/-- Compare an angular free-column row in blocks covering twelve entries. -/
abbrev chunks12 (L R : I → Fin 12 → A) (i : I) : Prop :=
  RowCheck.chunk L R i 0 4 = true ∧
  RowCheck.chunk L R i 4 4 = true ∧
  RowCheck.chunk L R i 8 4 = true

theorem finish12 (L R : I → Fin 12 → A) (i : I) (ok : chunks12 L R i) :
    RowCheck.Prefix L R i 12 := by
  have p0 := RowCheck.start L R i
  have p4 := RowCheck.extend L R i 0 4 p0 ok.1
  have p8 := RowCheck.extend L R i 4 4 p4 ok.2.1
  exact RowCheck.extend L R i 8 4 p8 ok.2.2

/-- Compare 24 angular pivot entries by consecutive blocks. -/
abbrev chunks24 (L R : I → Fin 24 → A) (i : I) : Prop :=
  RowCheck.chunk L R i 0 4 = true ∧
  RowCheck.chunk L R i 4 4 = true ∧
  RowCheck.chunk L R i 8 4 = true ∧
  RowCheck.chunk L R i 12 4 = true ∧
  RowCheck.chunk L R i 16 4 = true ∧
  RowCheck.chunk L R i 20 4 = true

theorem finish24 (L R : I → Fin 24 → A) (i : I) (ok : chunks24 L R i) :
    RowCheck.Prefix L R i 24 := by
  have p0 := RowCheck.start L R i
  have p4 := RowCheck.extend L R i 0 4 p0 ok.1
  have p8 := RowCheck.extend L R i 4 4 p4 ok.2.1
  have p12 := RowCheck.extend L R i 8 4 p8 ok.2.2.1
  have p16 := RowCheck.extend L R i 12 4 p12 ok.2.2.2.1
  have p20 := RowCheck.extend L R i 16 4 p16 ok.2.2.2.2.1
  exact RowCheck.extend L R i 20 4 p20 ok.2.2.2.2.2

/-- Compare 34 radial pivot entries by consecutive blocks. -/
abbrev chunks34 (L R : I → Fin 34 → A) (i : I) : Prop :=
  RowCheck.chunk L R i 0 4 = true ∧
  RowCheck.chunk L R i 4 4 = true ∧
  RowCheck.chunk L R i 8 4 = true ∧
  RowCheck.chunk L R i 12 4 = true ∧
  RowCheck.chunk L R i 16 4 = true ∧
  RowCheck.chunk L R i 20 4 = true ∧
  RowCheck.chunk L R i 24 4 = true ∧
  RowCheck.chunk L R i 28 4 = true ∧
  RowCheck.chunk L R i 32 2 = true

theorem finish34 (L R : I → Fin 34 → A) (i : I) (ok : chunks34 L R i) :
    RowCheck.Prefix L R i 34 := by
  have p0 := RowCheck.start L R i
  have p4 := RowCheck.extend L R i 0 4 p0 ok.1
  have p8 := RowCheck.extend L R i 4 4 p4 ok.2.1
  have p12 := RowCheck.extend L R i 8 4 p8 ok.2.2.1
  have p16 := RowCheck.extend L R i 12 4 p12 ok.2.2.2.1
  have p20 := RowCheck.extend L R i 16 4 p16 ok.2.2.2.2.1
  have p24 := RowCheck.extend L R i 20 4 p20 ok.2.2.2.2.2.1
  have p28 := RowCheck.extend L R i 24 4 p24 ok.2.2.2.2.2.2.1
  have p32 := RowCheck.extend L R i 28 4 p28 ok.2.2.2.2.2.2.2.1
  exact RowCheck.extend L R i 32 2 p32 ok.2.2.2.2.2.2.2.2

end Chunks

theorem peel {n : Nat} {P : Fin (n+1) → Prop}
    (a : P 0) (b : ∀ i : Fin n, P i.succ) : ∀ i, P i :=
  fun i => Fin.cases a b i

theorem cover4 (P : Fin 4 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    : ∀ i, P i := by
  refine peel (n := 3) ?_ ?_
  · exact h0
  refine peel (n := 2) ?_ ?_
  · exact h1
  refine peel (n := 1) ?_ ?_
  · exact h2
  refine peel (n := 0) ?_ ?_
  · exact h3
  exact fun i => Fin.elim0 i

theorem cover6 (P : Fin 6 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5)
    : ∀ i, P i := by
  refine peel (n := 5) ?_ ?_
  · exact h0
  refine peel (n := 4) ?_ ?_
  · exact h1
  refine peel (n := 3) ?_ ?_
  · exact h2
  refine peel (n := 2) ?_ ?_
  · exact h3
  refine peel (n := 1) ?_ ?_
  · exact h4
  refine peel (n := 0) ?_ ?_
  · exact h5
  exact fun i => Fin.elim0 i

theorem cover24 (P : Fin 24 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    : ∀ i, P i := by
  refine peel (n := 23) ?_ ?_
  · exact h0
  refine peel (n := 22) ?_ ?_
  · exact h1
  refine peel (n := 21) ?_ ?_
  · exact h2
  refine peel (n := 20) ?_ ?_
  · exact h3
  refine peel (n := 19) ?_ ?_
  · exact h4
  refine peel (n := 18) ?_ ?_
  · exact h5
  refine peel (n := 17) ?_ ?_
  · exact h6
  refine peel (n := 16) ?_ ?_
  · exact h7
  refine peel (n := 15) ?_ ?_
  · exact h8
  refine peel (n := 14) ?_ ?_
  · exact h9
  refine peel (n := 13) ?_ ?_
  · exact h10
  refine peel (n := 12) ?_ ?_
  · exact h11
  refine peel (n := 11) ?_ ?_
  · exact h12
  refine peel (n := 10) ?_ ?_
  · exact h13
  refine peel (n := 9) ?_ ?_
  · exact h14
  refine peel (n := 8) ?_ ?_
  · exact h15
  refine peel (n := 7) ?_ ?_
  · exact h16
  refine peel (n := 6) ?_ ?_
  · exact h17
  refine peel (n := 5) ?_ ?_
  · exact h18
  refine peel (n := 4) ?_ ?_
  · exact h19
  refine peel (n := 3) ?_ ?_
  · exact h20
  refine peel (n := 2) ?_ ?_
  · exact h21
  refine peel (n := 1) ?_ ?_
  · exact h22
  refine peel (n := 0) ?_ ?_
  · exact h23
  exact fun i => Fin.elim0 i

theorem cover34 (P : Fin 34 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27)
    (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31)
    (h32 : P 32) (h33 : P 33)
    : ∀ i, P i := by
  refine peel (n := 33) ?_ ?_
  · exact h0
  refine peel (n := 32) ?_ ?_
  · exact h1
  refine peel (n := 31) ?_ ?_
  · exact h2
  refine peel (n := 30) ?_ ?_
  · exact h3
  refine peel (n := 29) ?_ ?_
  · exact h4
  refine peel (n := 28) ?_ ?_
  · exact h5
  refine peel (n := 27) ?_ ?_
  · exact h6
  refine peel (n := 26) ?_ ?_
  · exact h7
  refine peel (n := 25) ?_ ?_
  · exact h8
  refine peel (n := 24) ?_ ?_
  · exact h9
  refine peel (n := 23) ?_ ?_
  · exact h10
  refine peel (n := 22) ?_ ?_
  · exact h11
  refine peel (n := 21) ?_ ?_
  · exact h12
  refine peel (n := 20) ?_ ?_
  · exact h13
  refine peel (n := 19) ?_ ?_
  · exact h14
  refine peel (n := 18) ?_ ?_
  · exact h15
  refine peel (n := 17) ?_ ?_
  · exact h16
  refine peel (n := 16) ?_ ?_
  · exact h17
  refine peel (n := 15) ?_ ?_
  · exact h18
  refine peel (n := 14) ?_ ?_
  · exact h19
  refine peel (n := 13) ?_ ?_
  · exact h20
  refine peel (n := 12) ?_ ?_
  · exact h21
  refine peel (n := 11) ?_ ?_
  · exact h22
  refine peel (n := 10) ?_ ?_
  · exact h23
  refine peel (n := 9) ?_ ?_
  · exact h24
  refine peel (n := 8) ?_ ?_
  · exact h25
  refine peel (n := 7) ?_ ?_
  · exact h26
  refine peel (n := 6) ?_ ?_
  · exact h27
  refine peel (n := 5) ?_ ?_
  · exact h28
  refine peel (n := 4) ?_ ?_
  · exact h29
  refine peel (n := 3) ?_ ?_
  · exact h30
  refine peel (n := 2) ?_ ?_
  · exact h31
  refine peel (n := 1) ?_ ?_
  · exact h32
  refine peel (n := 0) ?_ ?_
  · exact h33
  exact fun i => Fin.elim0 i

end Butson.EightGap.Spin.JointRows
