import uniform.Weighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
namespace Uniform
def h (q d : ℕ) : ℚ := d - ((q : ℚ) + 1)
def p (q d : ℕ) : ℚ := h q d / ((q : ℚ) + 1)
def eps (q d : ℕ) : ℚ :=
  let u : ℚ := 1 / q
  let z := p q d
  if d < q+3 then 0 else
    max 0 (((1-z)^2 - (2*z-1)*u + u^2) /
      (2*(1+u)*(2-z+u) / min z (1-z) + 1/(1-z)))
def loss (q d : ℕ) : ℚ := (h q d - ((q : ℚ) + 1)/2)^2
def charge (q d : ℕ) : ℚ := (q : ℚ) * (q-1 : ℚ) * h q d - loss q d
def cost (q d : ℕ) : ℚ := (q : ℚ)^3 * (1 - p q d - eps q d)
def G (q d : ℕ) : ℚ := charge q d - cost q d
end Uniform
