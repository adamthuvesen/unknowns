import crown.Petals

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V]

/-- Edges through the chosen vertex. Their remaining triples are disjoint. -/
def arms (E : Finset (Finset V)) (x : V) := E.filter (x ∈ ·)

def neighbors (E : Finset (Finset V)) (x : V) := (arms E x).biUnion fun i => i.erase x

/-- External edges meeting at least D − 3 of the D triples. -/
def kept (E : Finset (Finset V)) (x : V) :=
  E.filter fun f => x ∉ f ∧ degree E x ≤ (f ∩ neighbors E x).card + 3

def avoiding (E : Finset (Finset V)) (x : V) (i : Finset V) :=
  (kept E x).filter (Disjoint i)

def t (E : Finset (Finset V)) (x y : V) := degree (kept E x) y

/-- Retained edges through y that miss arm i. -/
def p (E : Finset (Finset V)) (x y : V) (i : Finset V) := degree (avoiding E x i) y

/-- The contribution of a single neighbor to the sum at x. -/
def cost (E : Finset (Finset V)) (x y : V) : ℤ :=
  let T : ℤ := t E x y
  let S : ℤ := ∑ i ∈ arms E x, (p E x y i : ℤ)
  let Q : ℤ := ∑ i ∈ arms E x, (p E x y i : ℤ)^2
  if degree E x = 6 then 6*S - 3*T - Q else 15*T - Q

def quota (d : ℕ) : ℤ := if d = 6 then 56 else 72

def pay (d : ℕ) : ℤ := if d < 8 then (2100 / d : ℕ) else 0

def transfer {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (x : V)
    (e : Finset V) : ℤ :=
  if degree E x = 6 ∨ degree E x = 7 then
    3*((∑ y ∈ e.erase x, cost E x y) - quota (degree E x)) else 0
end Petals.Four
