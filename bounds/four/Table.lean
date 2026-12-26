import four.Definitions

namespace Petals.Four

/-- Cost by degree of the centre D, number t of retained edges, and
whether each column contains at most three edges. -/
def entry (D t : ℕ) (small : Bool) : ℤ :=
  if D = 6 then
    match t with
    | 1 => 7
    | 2 => 10
    | 3 => 9
    | 4 => if small then 19 else 16
    | 5 => if small then 25 else 17
    | 6 => if small then 24 else 12
    | _ => 0
  else
    match t with
    | 1 => 12
    | 2 => 18
    | 3 => 18
    | 4 => if small then 30 else 24
    | 5 => if small then 36 else 30
    | 6 => 36
    | _ => 0

def floorCost (D a b c : ℕ) : ℤ :=
  if 8 ≤ a ∨ 8 ≤ b ∨ 8 ≤ c then 0
  else if (5 ≤ a ∧ 5 ≤ b) ∨ (5 ≤ a ∧ 5 ≤ c) ∨ (5 ≤ b ∧ 5 ≤ c) then
    entry D (a-1) true
  else if 5 ≤ a then
    if b = 4 ∨ c = 4 then min (entry D (a-1) false) (entry D (a-1-(7-D)) false) else 0
  else if 5 ≤ b ∨ 5 ≤ c then entry D (a-1) false
  else 0


/-- Degrees above seven all give the same row of the edge calculation. -/
def cap (d : ℕ) := min d 8

def net (a b c d : ℕ) : ℤ :=
  pay a + if a = 6 ∨ a = 7 then
    3 * (floorCost a b c d + floorCost a c b d + floorCost a d b c - quota a)
  else 0

def legal (a b c d : ℕ) : Prop :=
  2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d →
  (a = 8 → b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4) ∧
  (b = 8 → a ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4) ∧
  (c = 8 → a ≤ 4 ∧ b ≤ 4 ∧ d ≤ 4) ∧
  (d = 8 → a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4)

def profile (a b c d : ℕ) : Prop :=
  (a = 8 ∧ b = 4 ∧ c = 4 ∧ d = 4) ∨ (a = 4 ∧ b = 8 ∧ c = 4 ∧ d = 4) ∨
  (a = 4 ∧ b = 4 ∧ c = 8 ∧ d = 4) ∨ (a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 8)

def totalNet (a b c d : ℕ) : ℤ :=
  net a b c d + net b a c d + net c a b d + net d a b c

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem checkNet : ∀ a b c d : Fin 8,
    legal (a.val+1) (b.val+1) (c.val+1) (d.val+1) →
    1575 ≤ totalNet (a.val+1) (b.val+1) (c.val+1) (d.val+1) ∧
    (totalNet (a.val+1) (b.val+1) (c.val+1) (d.val+1) ≤ 1575 →
      profile (a.val+1) (b.val+1) (c.val+1) (d.val+1)) := by
  unfold legal profile
  decide +kernel

end Petals.Four
#print axioms Petals.Four.checkNet
