import quarter.Kernel

namespace Petals.Quarter

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && every n p

/-- Two sets that share a line, have no common point there and leave out some line. -/
def forced (D k l s m : ℕ) : Bool := Nat.beq m 0 && Nat.ble 1 s && Nat.blt (k + l - s) D

def size (k : ℕ) : Bool := Nat.beq k 1 || Nat.beq k 3 || Nat.beq k 4 || Nat.beq k 5

/-- Two virtual words lie on different lines. A forced pair has no set of size five. -/
def pairRule (D k l s m : ℕ) : Bool :=
  bif Nat.beq k 1 then !Nat.beq l 1 || Nat.beq s 0
  else Nat.beq l 1 || !forced D k l s m || (!Nat.beq k 5 && !Nat.beq l 5)

/-- What is known about three words, from the view of the first one: the sizes, the pair rule
for the first two, the rule for sets of size four, and the rule behind a virtual word. The checks
use `Nat.beq` and its relatives because the kernel evaluates them directly. -/
def rule (D c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℕ) : Bool :=
  let f := c1+c4+c5+c6+c7+c10+c11+c12+c13+c14
  let g := c2+c4+c5+c8+c9+c10+c11+c12+c13+c14
  let h := c3+c6+c7+c8+c9+c10+c11+c12+c13+c14
  let s := c4+c5+c10+c11+c12+c13+c14
  let a := c4+c10+c11
  let d := c8+c10+c13
  size f && pairRule D f g s a &&
  (bif Nat.beq f 1 then
    !(Nat.beq g 5 && Nat.beq h 5) || Nat.beq c13 0 && (Nat.beq c14 0 || Nat.beq d 1)
  else !(Nat.beq f 4 && forced D f g s a && forced D f h (c6+c7+c10+c11+c12+c13+c14) (c6+c10+c12) &&
    !Nat.beq g 1 && !Nat.beq h 1) || Nat.beq d 0)

/-- Three words that obey the rules add nothing positive, summed over the three roles. -/
def leaf (T : Table) (D c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℕ) : Bool :=
  if rule D c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 then
  if rule D c2 c3 c1 c8 c9 c4 c5 c6 c7 c10 c13 c11 c12 c14 then
  if rule D c3 c1 c2 c6 c7 c8 c9 c4 c5 c10 c12 c13 c11 c14 then
  decide (kernel T c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 +
    kernel T c0 c2 c3 c1 c8 c9 c4 c5 c6 c7 c10 c13 c11 c12 c14 +
    kernel T c0 c3 c1 c2 c6 c7 c8 c9 c4 c5 c10 c12 c13 c11 c14 ≤ 0) else true else true else true

/-- All pattern counts of three words with sizes up to five and pairwise at most one common
point, for given values of c4, c6 and c8. -/
def slice (T : Table) (D c4 c6 c8 : ℕ) : Bool :=
  every (min (2 - c4) (min (2 - c6) (2 - c8))) fun c10 =>
  every (2 - c10 - c4) fun c11 => every (2 - c10 - c6) fun c12 => every (2 - c10 - c8) fun c13 =>
  every (6 - (c4+c6+c10+c11+c12+c13)) fun c14 =>
  every (min (6 - (c4+c6+c10+c11+c12+c13+c14)) (6 - (c4+c8+c10+c11+c12+c13+c14))) fun c5 =>
  every (min (6 - (c4+c5+c6+c10+c11+c12+c13+c14)) (6 - (c6+c8+c10+c11+c12+c13+c14))) fun c7 =>
  every (min (min (6 - (c4+c5+c8+c10+c11+c12+c13+c14)) (6 - (c6+c7+c8+c10+c11+c12+c13+c14)))
    (D + 1 - (c4+c5+c6+c7+c8+c10+c11+c12+c13+c14))) fun c9 =>
  every (min (6 - (c4+c5+c6+c7+c10+c11+c12+c13+c14))
    (D + 1 - (c4+c5+c6+c7+c8+c9+c10+c11+c12+c13+c14))) fun c1 =>
  every (min (6 - (c4+c5+c8+c9+c10+c11+c12+c13+c14))
    (D + 1 - (c1+c4+c5+c6+c7+c8+c9+c10+c11+c12+c13+c14))) fun c2 =>
  every (min (6 - (c6+c7+c8+c9+c10+c11+c12+c13+c14))
    (D + 1 - (c1+c2+c4+c5+c6+c7+c8+c9+c10+c11+c12+c13+c14))) fun c3 =>
  leaf T D (D - (c1+c2+c3+c4+c5+c6+c7+c8+c9+c10+c11+c12+c13+c14))
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14

/-- Every slice passes. The slices are checked one by one, which keeps the memory use low. -/
def Triples (T : Table) (D : ℕ) : Prop :=
  ∀ c4 < 2, ∀ c6 < 2, ∀ c8 < 2, slice T D c4 c6 c8 = true

/-- A certificate: the rows, the common scale, the credit of a virtual word, what it pays for a
word on its line off its point, and two multipliers. -/
structure Cert where
  table : Table
  scale : ℤ
  credit : ℤ
  share : ℤ
  outside : ℤ
  line : ℤ

/-- What a word may take from another one. -/
def gain (C : Cert) (D k l s m : ℕ) : ℤ :=
  if k = 1 then (if l ≠ 1 ∧ s = 1 then (if m = 1 then C.scale else C.share + C.line) else 0)
  else if k = 3 ∧ l ≠ 1 ∧ forced D k l s m then C.outside * s else 0

/-- What a word costs by itself. -/
def cost (C : Cert) (k : ℕ) : ℤ :=
  if k = 1 then C.credit + 12 * C.line else C.scale * k + (if k = 3 then 18 * C.outside else 0)

/-- All terms with two different words, where p, q, a, b count the lines met by the first only,
by the second only, by both in one point, and by both in different points. -/
def couple (T : Table) (z p q a b : ℕ) : ℤ :=
  kernel T z 0 0 q p 0 0 0 0 0 a b 0 0 0 + kernel T z 0 q 0 0 0 p 0 0 0 a 0 b 0 0 +
  kernel T z q 0 0 0 0 0 0 p 0 a 0 0 b 0 + kernel T z 0 p q 0 0 0 0 a b 0 0 0 0 0

def couples (C : Cert) (D : ℕ) : Bool :=
  every 6 fun p => every 6 fun q => every 2 fun a => every 6 fun b =>
    !(Nat.ble (p+q+a+b) D && size (p+a+b) && size (q+a+b) &&
      pairRule D (p+a+b) (q+a+b) (a+b) a && pairRule D (q+a+b) (p+a+b) (a+b) a) ||
    decide (couple C.table (D-(p+q+a+b)) p q a b + couple C.table (D-(p+q+a+b)) q p a b ≤
      gain C D (p+a+b) (q+a+b) (a+b) a + gain C D (q+a+b) (p+a+b) (a+b) a)

def single (T : Table) (z k : ℕ) : ℤ :=
  kernel T z 0 0 0 0 0 0 0 0 0 k 0 0 0 0 + kernel T z 0 0 0 0 0 0 0 k 0 0 0 0 0 0 +
  kernel T z 0 0 k 0 0 0 0 0 0 0 0 0 0 0 + kernel T z 0 k 0 0 0 0 0 0 0 0 0 0 0 0

def singles (C : Cert) (D : ℕ) : Bool :=
  every 6 fun k => !size k || decide (single C.table (D-k) k ≤ -cost C k)

/-- The kernel of three empty words, which bounds the value of every family. -/
def top (C : Cert) (D : ℕ) : ℤ := kernel C.table D 0 0 0 0 0 0 0 0 0 0 0 0 0 0

end Petals.Quarter
