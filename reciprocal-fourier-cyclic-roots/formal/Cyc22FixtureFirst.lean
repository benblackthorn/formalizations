module

public import Cyc22ElevenResidue
public import Cyc22FixtureCells

public section

/- Every decoder entry is compared to decoder itself; the second component checks the actual
product in backCell. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.First

/-- Ten evaluation points modulo 90971 for the reference minor. -/
@[expose]
def x : D → ZMod 90971 :=
  vec10 38181 69457 42096 82719 53932 49107 42057 49196 74239 44841

/-- Decoder scale negative 8270 modulo 90971. -/
def u : ZMod 90971 := -8270

/-- Explicit ten-by-ten coefficient table modulo 90971. -/
def shown (i : D) : D → ZMod 90971 :=
  match i.val with
  | 0 => vec10 79230 10226 70604 66911 69528 12076 20987 20338 75952 29004
  | 1 => vec10 50226 25245 50266 45924 57452 33519 45047 40705 65726 40745
  | 2 => vec10 3278 80210 1076 87278 81269 74043 649 8262 9041 18778
  | 3 => vec10 58892 31669 60378 37907 48541 36136 32728 35357 63876 49371
  | 4 => vec10 58243 30593 41600 54835 59302 27095 42430 32079 55614 53064
  | 5 => vec10 67154 21967 49617 56685 49190 32443 36006 44398 46948 50447
  | 6 => vec10 9702 72193 3693 81930 89895 82709 10761 90322 87693 16928
  | 7 => vec10 12319 80859 82345 88354 84547 1850 8911 82305 5348 8017
  | 8 => vec10 8626 89121 85623 78652 2617 82060 82954 10112 6424 8666
  | _ => vec10 69004 34286 58528 46573 40524 23817 41354 41781 54965 44023

theorem point_checks : ∀ k : D,
    x k = points (38181 : ZMod 90971) k ∧ rootCell x k = true :=
  cover10 (fun k => x k = points (38181 : ZMod 90971) k ∧ rootCell x k = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks0 : ∀ j : Fin 10,
  decoder x u 0 j = shown 0 j ∧ backCell x u 0 j = true :=
  cover10 (fun j => decoder x u 0 j = shown 0 j ∧ backCell x u 0 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks1 : ∀ j : Fin 10,
  decoder x u 1 j = shown 1 j ∧ backCell x u 1 j = true :=
  cover10 (fun j => decoder x u 1 j = shown 1 j ∧ backCell x u 1 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks2 : ∀ j : Fin 10,
  decoder x u 2 j = shown 2 j ∧ backCell x u 2 j = true :=
  cover10 (fun j => decoder x u 2 j = shown 2 j ∧ backCell x u 2 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks3 : ∀ j : Fin 10,
  decoder x u 3 j = shown 3 j ∧ backCell x u 3 j = true :=
  cover10 (fun j => decoder x u 3 j = shown 3 j ∧ backCell x u 3 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks4 : ∀ j : Fin 10,
  decoder x u 4 j = shown 4 j ∧ backCell x u 4 j = true :=
  cover10 (fun j => decoder x u 4 j = shown 4 j ∧ backCell x u 4 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks5 : ∀ j : Fin 10,
  decoder x u 5 j = shown 5 j ∧ backCell x u 5 j = true :=
  cover10 (fun j => decoder x u 5 j = shown 5 j ∧ backCell x u 5 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks6 : ∀ j : Fin 10,
  decoder x u 6 j = shown 6 j ∧ backCell x u 6 j = true :=
  cover10 (fun j => decoder x u 6 j = shown 6 j ∧ backCell x u 6 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks7 : ∀ j : Fin 10,
  decoder x u 7 j = shown 7 j ∧ backCell x u 7 j = true :=
  cover10 (fun j => decoder x u 7 j = shown 7 j ∧ backCell x u 7 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks8 : ∀ j : Fin 10,
  decoder x u 8 j = shown 8 j ∧ backCell x u 8 j = true :=
  cover10 (fun j => decoder x u 8 j = shown 8 j ∧ backCell x u 8 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem decode_checks9 : ∀ j : Fin 10,
  decoder x u 9 j = shown 9 j ∧ backCell x u 9 j = true :=
  cover10 (fun j => decoder x u 9 j = shown 9 j ∧ backCell x u 9 j = true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem decode_checks : ∀ i : Fin 10, ∀ j : Fin 10,
  decoder x u i j = shown i j ∧ backCell x u i j = true :=
  cover10 (fun i => ∀ j : Fin 10, decoder x u i j = shown i j ∧ backCell x u i j = true)
    decode_checks0 decode_checks1 decode_checks2 decode_checks3 decode_checks4
    decode_checks5 decode_checks6 decode_checks7 decode_checks8 decode_checks9

theorem good : Good x u where
  roots := fun k => (point_checks k).2
  left := fun i j => (decode_checks i j).2

end Cyc22.Eleven.Fixture.First
end
