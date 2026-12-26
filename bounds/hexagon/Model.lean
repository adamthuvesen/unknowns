import hexagon.Pairs
import hexagon.Weighted

open Finset
open scoped Classical
noncomputable section
namespace Hexagon.Weighted

variable {V E : Type} [Fintype V]

def flag (P : Prop) : ℝ := if P then 1 else 0
def adjW (adj : V → V → Prop) (x y : V) : ℝ := flag (adj x y)
def step (arrow : V → V → Prop) (u x : V) : ℝ := 1 + flag (arrow u x)
def live (adj : V → V → Prop) (u x y v : V) : Prop :=
  Survives adj u x y ∧ Survives adj x y v
def mass (adj arrow : V → V → Prop) (x y u v : V) : ℝ :=
  flag (live adj u x y v) * step arrow u x
def kept (adj arrow : V → V → Prop) (F : V → Kind) (x y : V) : ℝ :=
  ∑ u, ∑ v, mass adj arrow x y u v * H (F u).x (F v).x
def full (adj arrow : V → V → Prop) (F : V → Kind) (x y : V) : ℝ :=
  ∑ u, ∑ v, adjW adj x u * adjW adj y v * step arrow u x * H (F u).x (F v).x

structure Edges (adj arrow : V → V → Prop) (X Y : E → V) : Prop where
  graph : GraphLaws adj
  orient : Orientation adj arrow
  respect : Respects adj arrow
  unique : ∀ e f, X e = X f → Y e = Y f → e = f
  covers : ∀ x y, arrow x y ↔ ∃ e, X e = x ∧ Y e = y

variable {adj arrow : V → V → Prop} {X Y : E → V}

omit [Fintype V] in
theorem Edges.dir (ed : Edges adj arrow X Y) (e : E) : arrow (X e) (Y e) :=
  (ed.covers _ _).mpr ⟨e,rfl,rfl⟩
omit [Fintype V] in
theorem Edges.edge (ed : Edges adj arrow X Y) (e : E) : adj (X e) (Y e) :=
  (ed.orient.1 _ _).mpr (.inl (ed.dir e))

end Hexagon.Weighted
