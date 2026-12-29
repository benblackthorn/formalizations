module

public import Cyc22ElevenResidue
public import Cyc22FixtureCells

public section

/- Every decoder entry is compared to decoder itself; the second component checks the actual
product in backCell. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Second

/-- Ten evaluation points modulo 91081 for the reference minor. -/
@[expose]
def x : D → ZMod 91081 :=
  vec10 11795 41338 25117 59603 54227 36683 41235 85366 82596 17444

/-- Decoder scale negative 8280 modulo 91081. -/
def u : ZMod 91081 := -8280

/-- Explicit ten-by-ten coefficient table modulo 91081. -/
def shown (i : D) : D → ZMod 91081 :=
  match i.val with
  | 0 => vec10 15488 79043 22557 27702 53031 62906 45932 33640 50452 64655
  | 1 => vec10 41914 28591 79998 72851 81206 9875 18230 11083 62490 49167
  | 2 => vec10 56117 33111 60607 5145 37543 89332 12292 61815 22750 76693
  | 3 => vec10 72929 26012 34595 54128 7099 35204 30444 74269 78627 42098
  | 4 => vec10 60637 56486 48983 55877 65069 12454 83982 18152 16812 36953
  | 5 => vec10 43663 63555 67706 39740 19391 40349 86561 5938 76878 11624
  | 6 => vec10 53538 14388 85936 68331 30474 29266 57970 78789 34964 1749
  | 7 => vec10 78867 45403 7069 65752 2579 74944 74107 60066 27895 18723
  | 8 => vec10 84012 16137 63186 12214 25329 16974 72358 45678 88502 31015
  | _ => vec10 27526 51341 50732 85143 79457 47418 23375 71690 4520 14203

theorem point_checks : ∀ k : D,
    x k = points (11795 : ZMod 91081) k ∧ rootCell x k = true :=
  cover10 (fun k => x k = points (11795 : ZMod 91081) k ∧ rootCell x k = true)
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

end Cyc22.Eleven.Fixture.Second
end
