import five.Definitions

namespace Petals.Five

def low (D : ℕ) : ℤ := if D = 7 then -180 else 0

/-- Lower bounds for the cost with t kept edges at a point of degree D. When `small`
is true, at most four kept edges miss any one group. -/
def entry (D t : ℕ) (small : Bool) : ℤ :=
  let row : List ℤ :=
    if D = 7 then
      if small then [0, 58, 88, 90, 64, 178, 260, 280, 248]
      else [0, 58, 88, 90, 64, 140, 161, 140, 104]
    else if D = 8 then
      if small then [0, 15, 24, 27, 24, 43, 56, 63, 64]
      else [0, 15, 24, 27, 24, 35, 48, 49, 48]
    else
      if small then [0, 24, 40, 48, 48, 72, 88, 96, 96]
      else [0, 24, 40, 48, 48, 60, 72, 84, 96]
  row.getD t (low D)

/-- The bound at a point of degree d when r is the largest degree among the other
three points of the edge. -/
def floorCost (D d r : ℕ) : ℤ :=
  if 10 ≤ d then low D
  else if 6 ≤ r then entry D (d-1) true
  else if 6 ≤ d ∧ r = 5 then
    if D = 9 then entry D (d-1) false
    else min (entry D (d-1) false) (min (entry D (d-2) false) (entry D (d-3) false))
  else 0

/-- Degrees above nine all give the same row of the edge calculation. -/
def cap (d : ℕ) := min d 10

/-- Weight at a point of degree D, given the bounds for the other four points. -/
def net (D : ℕ) (total : ℤ) : ℤ :=
  pay D + if Active D then factor D * (total - quota D) else 0

/-- The weight of an edge with degrees a ≥ b ≥ c ≥ d ≥ e. -/
def totalNet (a b c d e : ℕ) : ℤ :=
  net a (floorCost a b c + floorCost a c b + floorCost a d b + floorCost a e b) +
  net b (floorCost b a c + floorCost b c a + floorCost b d a + floorCost b e a) +
  net c (floorCost c a b + floorCost c b a + floorCost c d a + floorCost c e a) +
  net d (floorCost d a b + floorCost d b a + floorCost d c a + floorCost d e a) +
  net e (floorCost e a b + floorCost e b a + floorCost e c a + floorCost e d a)

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem checkNet : ∀ a b : Fin 10, b ≤ a → ∀ c : Fin 10, c ≤ b → ∀ d : Fin 10, d ≤ c →
    ∀ e : Fin 10, e ≤ d → (1 ≤ e.val → a.val = 9 → b.val ≤ 4) →
    8000 ≤ totalNet (a.val+1) (b.val+1) (c.val+1) (d.val+1) (e.val+1) := by
  decide +kernel

/-- The linear and quadratic parts of the cost for a, b and c kept edges that meet
three, four and five groups. -/
def linearPart (D a b c : ℕ) : ℤ := a * reward D 3 + b * reward D 4 + c * reward D 5
def slackPart (D a b c : ℕ) : ℤ :=
  a * a * slack D 3 3 + 2 * a * b * slack D 3 4 + 2 * a * c * slack D 3 5
def missed (D a b c : ℕ) : ℕ := (D-3)*a + (D-4)*b + (D-5)*c

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem checkEntry : ∀ d : Fin 3, ∀ small : Bool, ∀ a : Fin 13, (1 ≤ d.val → a.val = 0) →
    ∀ b : Fin 13, (d.val = 2 → b.val = 0) → ∀ c : Fin 13,
    let D := d.val+7
    let T := a.val+b.val+c.val
    let P := missed D a b c
    let U := if small then min T 4 else T
    (D-1)*(T-4) ≤ P → P ≤ (D-1)*U →
    entry D T small + scale D * ((((T-4)+U)*P : ℕ) - ((D-1)*((T-4)*U) : ℕ)) ≤
      linearPart D a b c + slackPart D a b c := by
  decide +kernel

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem checkOutside : ∀ d : Fin 2, ∀ a : Fin 13, (d.val = 1 → a.val = 0) → ∀ b : Fin 13,
    let D := d.val+7
    let T := a.val+b.val
    let P := missed D a b 0
    D*(T-4) ≤ P →
    scale D * ((((T-4)+T)*P : ℕ) - (D*((T-4)*T) : ℕ)) ≤ outside D * T + slackPart D a b 0 := by
  decide +kernel

end Petals.Five
#print axioms Petals.Five.checkNet
