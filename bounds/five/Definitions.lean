import four.Support

namespace Petals.Five
open Finset Four

variable {V : Type*} [DecidableEq V]

/-- The number of groups at x met by an edge avoiding x. -/
def meets (E : Finset (Finset V)) (x : V) (f : Finset V) : ℕ := (f ∩ neighbors E x).card

/-- Edges avoiding x that meet at least D − 4 of the D groups. -/
def kept (E : Finset (Finset V)) (x : V) :=
  E.filter fun f => x ∉ f ∧ degree E x ≤ meets E x f + 4

def t (E : Finset (Finset V)) (x y : V) := degree (kept E x) y

/-- The number of edges in A that miss group i. -/
def misses (A : Finset (Finset V)) (i : Finset V) := (A.filter (Disjoint i)).card

/-- Kept edges through y that miss group i. -/
def p (E : Finset (Finset V)) (x y : V) (i : Finset V) := misses (arms (kept E x) y) i

/-- The number of groups missed by both edges. -/
def joint (E : Finset (Finset V)) (x : V) (f g : Finset V) :=
  ((arms E x).filter fun i => Disjoint i f ∧ Disjoint i g).card

/-- All weights at a point of degree seven are multiplied by seven. -/
def scale (D : ℕ) : ℤ := if D = 7 then 7 else 1

/-- Two edges meeting k and l of seven groups can be disjoint when k + l ≤ 7.
The other entries make the remaining quadratic form have rank one. -/
def slack (D k l : ℕ) : ℤ :=
  if D = 7 then
    if k = 3 ∧ l = 3 then 7
    else if (k = 3 ∧ l = 4) ∨ (k = 4 ∧ l = 3) then 3
    else if (k = 3 ∧ l = 5) ∨ (k = 5 ∧ l = 3) then 2
    else 0
  else 0

def kernel (E : Finset (Finset V)) (x : V) (f g : Finset V) : ℤ :=
  scale (degree E x) * joint E x f g - slack (degree E x) (meets E x f) (meets E x g)

def reward (D k : ℕ) : ℤ :=
  if D = 7 then if k = 3 then 125 else if k = 4 then 115 else 72
  else if D = 8 then if k = 4 then 26 else 18
  else 28

/-- The charge per kept edge at a point outside the groups. -/
def outside (D : ℕ) : ℤ := if D = 7 then 85 else if D = 8 then 16 else 0

def quota (D : ℕ) : ℤ := if D = 7 then 847 else if D = 8 then 169 else 240

/-- The contribution of a single neighbor to the sum at x. -/
def cost (E : Finset (Finset V)) (x y : V) : ℤ :=
  (∑ f ∈ arms (kept E x) y, reward (degree E x) (meets E x f)) -
    ∑ f ∈ arms (kept E x) y, ∑ g ∈ arms (kept E x) y, kernel E x f g

/-- The degrees at which weight is moved. -/
def Active (D : ℕ) : Prop := D = 7 ∨ D = 8 ∨ D = 9

instance (D : ℕ) : Decidable (Active D) := by unfold Active; infer_instance

def pay (d : ℕ) : ℤ := if d < 10 then (10400 / d : ℕ) else 0

def factor (D : ℕ) : ℤ := if D = 7 then 1 else if D = 8 then 6 else 5

def transfer (E : Finset (Finset V)) (x : V) (e : Finset V) : ℤ :=
  if Active (degree E x) then
    factor (degree E x) * ((∑ y ∈ e.erase x, cost E x y) - quota (degree E x)) else 0

end Petals.Five
