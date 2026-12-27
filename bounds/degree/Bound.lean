import degree.Cover
import degree.Rows1
import degree.Rows2
import degree.Rows3
import degree.Rows4

namespace Hexagon.Degree

def Checked (A : Cell) : Prop := ∃ codes, row A cells codes = true

def Each (P : Cell → Prop) : List Cell → Prop
  | [] => True
  | A :: As => P A ∧ Each P As

theorem Each.get {P : Cell → Prop} : ∀ {As : List Cell}, Each P As → ∀ A ∈ As, P A
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, h, D, hD => by
    rcases List.mem_cons.mp hD with rfl | hD
    · exact h.1
    · exact h.2.get D hD

theorem checked : Each Checked cells :=
  ⟨⟨l0,row0⟩, ⟨l1,row1⟩, ⟨l2,row2⟩, ⟨l3,row3⟩, ⟨l4,row4⟩,
   ⟨l5,row5⟩, ⟨l6,row6⟩, ⟨l7,row7⟩, ⟨l8,row8⟩, ⟨l9,row9⟩,
   ⟨l10,row10⟩, ⟨l11,row11⟩, ⟨l12,row12⟩, ⟨l13,row13⟩, ⟨l14,row14⟩,
   ⟨l15,row15⟩, ⟨l16,row16⟩, ⟨l17,row17⟩, ⟨l18,row18⟩, ⟨l19,row19⟩,
   ⟨l20,row20⟩, ⟨l21,row21⟩, ⟨l22,row22⟩, ⟨l23,row23⟩, ⟨l24,row24⟩,
   ⟨l25,row25⟩, ⟨l26,row26⟩, ⟨l27,row27⟩, ⟨l28,row28⟩, ⟨l29,row29⟩,
   ⟨l30,row30⟩, ⟨l31,row31⟩, ⟨l32,row32⟩, ⟨l33,row33⟩, ⟨l34,row34⟩,
   ⟨l35,row35⟩, ⟨l36,row36⟩, ⟨l37,row37⟩, ⟨l38,row38⟩, ⟨l39,row39⟩,
   ⟨l40,row40⟩, ⟨l41,row41⟩, ⟨l42,row42⟩, ⟨l43,row43⟩, ⟨l44,row44⟩,
   ⟨l45,row45⟩, ⟨l46,row46⟩, ⟨l47,row47⟩, ⟨l48,row48⟩, ⟨l49,row49⟩,
   ⟨l50,row50⟩, ⟨l51,row51⟩, ⟨l52,row52⟩, ⟨l53,row53⟩, ⟨l54,row54⟩,
   ⟨l55,row55⟩, ⟨l56,row56⟩, ⟨l57,row57⟩, ⟨l58,row58⟩, ⟨l59,row59⟩, trivial⟩

/-- A simple graph on n vertices without a six-cycle has at most
0.59 n^(4/3) + 21000 n edges. Write r for the cube root of n. -/
theorem sixCycleBound {V : Type} [Fintype V] {adj : V → V → Prop}
    (sym : ∀ {a b}, adj a b → adj b a)
    (irr : ∀ a, ¬ adj a a)
    (free : NoSix adj) {r : ℝ} (hr : r^3 = (Fintype.card V : ℝ)) :
    (∑ x, ∑ y, Weighted.adjW adj x y) / 2 ≤
      0.59 * Fintype.card V * r + 21000 * Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hr' : 0 < r := by
      by_contra! hle
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hle, hr, pos]
    refine graphBound (adj := adj) ⟨sym, irr, free⟩ (localInequality fun A hA B hB => ?_) hr' hr
    obtain ⟨codes,ok⟩ := checked.get A hA
    exact row_mem ok B hB

#print axioms sixCycleBound
end Hexagon.Degree

open Lean in
run_elab
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``Hexagon.Degree.sixCycleBound do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
