import hexagon.Split

namespace Hexagon.Grid

private structure Row (α : Type) where
  first : α
  second : α
  third : α
  fourth : α

private def Row.get {α : Type} (r : Row α) : Idx → α
  | .a => r.first
  | .b => r.second
  | .c => r.third
  | .d => r.fourth

@[noinline] private def tab {α : Type} (f : Idx → α) : Row α :=
  ⟨f .a, f .b, f .c, f .d⟩

private theorem tab_get {α : Type} (f : Idx → α) (k : Idx) : (tab f).get k = f k := by
  cases k <;> rfl

structure Table where
  private rows : Row (Row (Row (Row (Row (Row Cell)))))

def Table.get (t : Table) (x i o y j q : Idx) : Cell :=
  (((((t.rows.get x).get i).get o).get y).get j).get q

/-- Materialize all coefficients before passing the grid to either child.
A table prevents Lean's eta expansion from delaying work until lookup. -/
@[noinline] def table (p : Grid) : Table :=
  ⟨tab fun x => tab fun i => tab fun o => tab fun y => tab fun j => tab (p x i o y j)⟩

@[simp] theorem table_get (p : Grid) : (table p).get = p := by
  funext x i o y j q
  simp only [table, Table.get, tab_get]

#print axioms table_get
end Hexagon.Grid
