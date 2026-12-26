import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {r : ℕ}

def degree (E : Finset (Finset V)) (x : V) : ℕ := (E.filter (x ∈ ·)).card

def Linear (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

def CrownFree (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, ∀ h ∈ E,
    f ≠ e → g ≠ e → h ≠ e →
    ¬ Disjoint f e → ¬ Disjoint g e → ¬ Disjoint h e →
    Disjoint f g → Disjoint f h → Disjoint g h → False

/-- Two distinct edges sharing a vertex cannot share a second one. -/
theorem Linear.excludes (lin : Linear E) {e f : Finset V} (he : e ∈ E) (hf : f ∈ E)
    (hne : f ≠ e) {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxf : x ∈ f)
    (hxy : x ≠ y) : y ∉ f :=
  fun hyf => hxy (card_le_one_iff.mp (lin e he f hf hne.symm)
    (mem_inter.mpr ⟨hx, hxf⟩) (mem_inter.mpr ⟨hy, hyf⟩))

/-- Through x, each forbidden point can block at most one edge besides the base. -/
theorem Linear.avoid (lin : Linear E) {e S : Finset V} {x : V} (hx : x ∉ S)
    (hd : S.card + 1 < degree E x) :
    ∃ f ∈ E, x ∈ f ∧ f ≠ e ∧ Disjoint f S := by
  let F := (E.filter (x ∈ ·)).erase e
  have large : S.card < F.card := by
    unfold degree at hd
    by_cases h : e ∈ E.filter (x ∈ ·)
    · unfold F; rw [card_erase_of_mem h]; omega
    · simp only [F, erase_eq_of_notMem h]; omega
  have facts {f : Finset V} (hf : f ∈ F) : f ∈ E ∧ x ∈ f :=
    mem_filter.mp (mem_erase.mp hf).2
  by_contra no
  have hit (f : Finset V) : ∃ v, f ∈ F → v ∈ f ∧ v ∈ S := by
    by_cases hf : f ∈ F
    · obtain ⟨v, hv⟩ := not_disjoint_iff.mp
        (fun h => no ⟨f, (facts hf).1, (facts hf).2, (mem_erase.mp hf).1, h⟩)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨x, fun h => (hf h).elim⟩
  choose p hp using hit
  apply large.not_ge
  apply card_le_card_of_injOn p (fun f hf => (hp f hf).2)
  intro f hf g hg heq
  by_contra ne
  have hn : x ≠ p f := fun eq => hx (eq.symm ▸ (hp f hf).2)
  exact lin.excludes (facts hf).1 (facts hg).1 (Ne.symm ne) (facts hf).2 (hp f hf).1
    (facts hg).2 hn (heq.symm ▸ (hp g hg).1)

private theorem restore {f g : Finset V} {x : V} (h : Disjoint f (g.erase x))
    (hx : x ∉ f) : Disjoint f g := by
  refine disjoint_left.mpr fun y hy hyg => disjoint_left.mp h hy ?_
  exact mem_erase.mpr ⟨fun heq => hx (heq ▸ hy), hyg⟩

/-- A base cannot support three distinct vertices with degrees ≥ 2r, r+1 and 2. -/
theorem degree_obstruction (uniform : ∀ f ∈ E, f.card = r)
    (lin : Linear E) (free : CrownFree E) {e : Finset V} (he : e ∈ E)
    {x y z : V} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dx : 2*r ≤ degree E x) (dy : r < degree E y) (dz : 2 ≤ degree E z) : False := by
  have hr : 0 < r := (uniform e he) ▸ card_pos.mpr ⟨x, hx⟩
  obtain ⟨f, hf, hzf, hfe, _⟩ := lin.avoid (e := e) (S := ∅) (x := z)
    (notMem_empty _) (by rw [card_empty]; omega)
  have hyf := lin.excludes he hf hfe hz hy hzf hyz.symm
  have hxf := lin.excludes he hf hfe hz hx hzf hxz.symm
  have cf : (f.erase z).card = r-1 := by rw [card_erase_of_mem hzf, uniform f hf]
  obtain ⟨g, hg, hyg, hge, hgf⟩ := lin.avoid (e := e) (S := f.erase z) (x := y)
    (fun h => hyf (mem_of_mem_erase h)) (by omega)
  have hzg := lin.excludes he hg hge hy hz hyg hyz
  have hxg := lin.excludes he hg hge hy hx hyg hxy.symm
  have cg : (g.erase y).card = r-1 := by rw [card_erase_of_mem hyg, uniform g hg]
  have size := card_union_le (f.erase z) (g.erase y)
  obtain ⟨h, hh, hxh, hhe, hdis⟩ := lin.avoid (e := e) (S := f.erase z ∪ g.erase y)
    (x := x) (by simp [hxf, hxg]) (by omega)
  have hzh := lin.excludes he hh hhe hx hz hxh hxz
  have hyh := lin.excludes he hh hhe hx hy hxh hxy
  obtain ⟨hhf, hhg⟩ := disjoint_union_right.mp hdis
  exact free e he h hh g hg f hf hhe hge hfe
    (not_disjoint_iff.mpr ⟨x, hxh, hx⟩) (not_disjoint_iff.mpr ⟨y, hyg, hy⟩)
    (not_disjoint_iff.mpr ⟨z, hzf, hz⟩) (restore hhg hyh) (restore hhf hzh) (restore hgf hzg)

/-- On a leafless edge through a high vertex, all the other degrees are ≤ r. -/
theorem low_neighbors (hr : 3 ≤ r) (uniform : ∀ f ∈ E, f.card = r)
    (lin : Linear E) (free : CrownFree E) {e : Finset V} (he : e ∈ E)
    (leafless : ∀ z ∈ e, 2 ≤ degree E z) {x : V} (hx : x ∈ e) (dx : 2*r ≤ degree E x)
    {y : V} (hy : y ∈ e) (hyx : y ≠ x) : degree E y ≤ r := by
  by_contra! dy
  have large : ({x,y} : Finset V).card < e.card :=
    card_le_two.trans_lt (by rw [uniform e he]; omega)
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card large
  simp only [mem_insert, mem_singleton, not_or] at hz'
  exact degree_obstruction uniform lin free he hx hy hz hyx.symm (Ne.symm hz'.1) (Ne.symm hz'.2)
    dx dy (leafless z hz)

variable [Fintype V]

def highCount (E : Finset (Finset V)) (r : ℕ) : ℕ :=
  (univ.filter fun x => 2*r ≤ degree E x).card

end Petals
