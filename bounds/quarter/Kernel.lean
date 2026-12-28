import quarter.Gram
import Mathlib.Tactic.NormNum

namespace Petals.Quarter
open Finset

/-- A word has one of the symbols 1, 2, 3, 4 on each line that its set meets, and 0 elsewhere. -/
abbrev Word (D : ℕ) := Fin D → Fin 5

/-- The pattern of three symbols: which are zero and which are equal. -/
def cls (x y z : Fin 5) : Fin 15 :=
  if x = 0 then
    if y = 0 then (if z = 0 then 0 else 3)
    else if z = 0 then 2 else if y = z then 8 else 9
  else if y = 0 then (if z = 0 then 1 else if z = x then 6 else 7)
  else if y = x then (if z = 0 then 4 else if z = x then 10 else 11)
  else if z = 0 then 5 else if z = x then 12 else if z = y then 13 else 14

/-- How many lines show each pattern. -/
def tally {D : ℕ} (φ : Fin D → Fin 15) (j : Fin 15) : ℕ := (univ.filter (φ · = j)).card

theorem tally_sum {D : ℕ} {M : Type} [CommSemiring M] (φ : Fin D → Fin 15) (a : Fin 15 → M) :
    ∑ l, a (φ l) = ∑ j, tally φ j * a j := by
  rw [← sum_fiberwise univ φ]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2], sum_const, nsmul_eq_mul]; rfl

def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Certificate rows, by the number of lines met by f and by g, the common lines, and the
common points (two stands for g = f). Each entry lists one row per kernel part. -/
abbrev Table := List (List (List (List (List (List ℤ)))))

def nth {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n+1 => nth d l n

/-- Evaluates n before it goes on, so that equal values lead to equal terms. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.casesOn n (k 0) fun m => k (m+1)

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

def forceInt {α : Type} (n : ℤ) (k : ℤ → α) : α :=
  Int.casesOn n (fun m => force m fun m => k (.ofNat m)) fun m => force m fun m => k (.negSucc m)

theorem forceInt_eq {α : Type} (n : ℤ) (k : ℤ → α) : forceInt n k = k n := by
  cases n
  · exact force_eq _ fun m => k (.ofNat m)
  · exact force_eq _ fun m => k (.negSucc m)

/-- Row i for a word that meets f in the given way. -/
def row (T : Table) (f g s m i : ℕ) : List ℤ :=
  nth [] (nth [] (nth [] (nth [] (nth [] T f) g) s) (min m 2)) i

/-- The product of row i of g and row j of h. -/
def entry (T : Table) (f g s a h t b i j : ℕ) : ℤ := dot (row T f g s a i) (row T f h t b j)

/-- Products of rows, weighted by a two by two table of kernels. -/
def pairing (y : ℕ → ℕ → ℤ) (i : ℕ) (P : Bool → Bool → ℤ) : ℤ :=
  y i i * P false false + y i (i+1) * P false true +
  (y (i+1) i * P true false + y (i+1) (i+1) * P true true)

/-- The three-point kernel of f, g, h, where ci lines show pattern i of `cls`. The word f meets n
lines and misses m. On the lines of f, g has gs symbols of f and go other ones. It has gn more
symbols on lines that f misses. The same holds for h. -/
def kernel (T : Table) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℕ) : ℤ :=
  force (c1+c4+c5+c6+c7+c10+c11+c12+c13+c14) fun n =>
  force (c0+c2+c3+c8+c9) fun m =>
  force (c4+c10+c11) fun gs =>
  force (c5+c12+c13+c14) fun go =>
  force (c2+c8+c9) fun gn =>
  force (c6+c10+c12) fun hs =>
  force (c7+c11+c13+c14) fun ho =>
  force (c3+c8+c9) fun hn =>
  force (gs+go) fun s =>
  force (hs+ho) fun t =>
  force (s+gn) fun g =>
  force (t+hn) fun h =>
  forceInt (2*c13 - c14) fun zi =>
  forceInt (3*c8 - c9) fun zo =>
  forceInt (m * (c8+c9 : ℕ) - gn * hn) fun lo =>
  let y := entry T n g s gs h t hs
  let A (c : Bool) : ℤ := bif c then go else gs
  let B (c : Bool) : ℤ := bif c then ho else hs
  let N (c d : Bool) : ℤ :=
    bif c then (bif d then (c13+c14 : ℕ) else c12) else bif d then c11 else c10
  let e (c : Bool) : ℤ := bif c then 1 else 0
  let lin (c d : Bool) : ℤ := n * N c d - A c * B d
  y 0 0 + pairing y 1 lin
    + pairing y 3 (fun c d => zi * ((n-1) * (N c d - e c * e d) - (A c - e c) * (B d - e d)))
    + pairing y 5 (fun c d => zo * lin c d)
    + y 7 7 * lo + y 8 8 * zi + y 9 9 * zo + y 10 10 * (zi * lo)
    + y 11 11 * (zo * ((m-1) * ((c8+c9 : ℕ) - 1) - (gn-1) * (hn-1)))
    + y 12 12 * (zi * zi - (4*c13 + c14)) + y 13 13 * (zi * zo) + y 14 14 * (zo * zo - (9*c8 + c9))

/-- The kernel of three words. -/
def at3 {D : ℕ} (T : Table) (f g h : Word D) : ℤ :=
  let c := tally fun l => cls (f l) (g l) (h l)
  kernel T (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10)
    (c 11) (c 12) (c 13) (c 14)

end Petals.Quarter
