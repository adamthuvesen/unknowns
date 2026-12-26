import hexagon.Factor
import hexagon.Sound

namespace Hexagon.Grid.Factor
open Idx
set_option maxHeartbeats 4000000

def grid (p : Box) : Grid := fun x i o y j q => pair (p.l x i o) (p.r y j q)

private theorem start_grid : grid start = root := by
  funext x i o y j q
  simp [grid, start, pair, root]

private theorem left (s : Bool) (k : Idx) (f : Idx → Row) (r : Row) :
    pair (mix s k f) r = branch s k (fun z => pair (f z) r) := by
  cases s <;> cases k <;> simp only [pair, mix, branch, blend, Cell.mk.injEq] <;>
    constructor <;> ring

private theorem right (s : Bool) (k : Idx) (l : Row) (f : Idx → Row) :
    pair l (mix s k f) = branch s k (fun z => pair l (f z)) := by
  cases s <;> cases k <;> simp only [pair, mix, branch, blend, Cell.mk.injEq] <;>
    constructor <;> ring

private theorem child_grid (p : Box) (axis : Axis) (s : Bool) :
    grid (child p axis s) = cut s axis (grid p) := by
  funext x i o y j q
  cases axis <;> simp only [grid, child, cut, left, right]

private theorem child_weight (p : Box) (axis : Axis) (s : Bool) :
    (child p axis s).w = 8 * p.w := by cases axis <;> rfl

private theorem good (w : Nat) (l r : Row) :
    test w l r = (pair l r).good w := by
  apply Bool.eq_iff_iff.mpr
  simp only [test, Cell.good, Nat.ble_eq, decide_eq_true_eq, Nat.mul_assoc]

/-- Factoring the table changes the cost of the calculation but preserves
every one of the cubic Bernstein inequalities. -/
theorem agrees (t : Plan) (p : Box) : run t p = t.run (grid p) p.w := by
  induction t generalizing p with
  | stop => simp only [run, Plan.run, passes, good, grid]
  | split axis lo hi ih il =>
    simp only [run, Plan.run, ih, il, child_grid, child_weight, table_get]

theorem certificate (h : Checked start) : Weighted.Certificate := by
  obtain ⟨t, ht⟩ := h
  rw [agrees, start_grid] at ht
  exact sufficient t ht

end Hexagon.Grid.Factor
