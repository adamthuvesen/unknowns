import hexagon.Replay
import hexagon.Cover
import hexagon.Root
import hexagon.Main

namespace Hexagon.Grid
set_option maxHeartbeats 1500000

private theorem each {f : Idx → Bool} (h : all4 f = true) (k : Idx) : f k = true := by
  simp only [all4, Bool.and_eq_true] at h
  cases k
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem Plan.sound (t : Plan) (p : Grid) (w : Nat) (hw : 0 < w)
    (ok : t.run p w = true) : Holds p w := by
  induction t generalizing p w with
  | stop =>
    apply leaf p w hw
    intro x i o y j q
    unfold Plan.run passes at ok
    exact each (each (each (each (each (each ok x) i) o) y) j) q
  | split axis lo hi ih il =>
    simp only [Plan.run, Bool.and_eq_true, table_get] at ok
    apply join p w axis
    intro r
    cases r
    · exact ih _ _ (by omega) ok.1
    · exact il _ _ (by omega) ok.2

private theorem unit {x : ℝ} (h : |x| ≤ 1) : (x+1)/2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [abs_le.mp h], by linarith [abs_le.mp h]⟩

theorem sufficient (t : Plan) (ok : t.run root 40500000 = true) : Weighted.Certificate := by
  have result := t.sound root 40500000 (by decide) ok
  intro X Y
  have h := result _ _ _ _ _ _ (unit X.hx) (unit X.hi) (unit X.ho)
    (unit Y.hx) (unit Y.hi) (unit Y.ho)
  rw [rootQ, rootD] at h
  norm_num at h
  linarith only [h]

#print axioms sufficient
end Hexagon.Grid
