import five.Definitions
import four.Local

namespace Petals.Five
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}

theorem kept_facts {f : Finset V} (hf : f ∈ kept E x) :
    f ∈ E ∧ x ∉ f ∧ degree E x ≤ meets E x f + 4 := mem_filter.mp hf

theorem meets_le (uniform : ∀ h ∈ E, h.card = 5) {f : Finset V} (hf : f ∈ kept E x) :
    meets E x f ≤ 5 :=
  (card_le_card inter_subset_left).trans (uniform f (kept_facts hf).1).le

theorem joint_self (lin : Linear E) {f : Finset V} (hf : f ∈ kept E x) :
    joint E x f f + meets E x f = degree E x := by
  obtain ⟨ef, xf, _⟩ := kept_facts hf
  unfold joint meets
  rw [← support_card lin ef xf]
  simp only [and_self]
  exact card_filter_add_card_filter_not _

private theorem indicator (A : Finset (Finset V)) (i : Finset V) :
    (misses A i : ℤ) = ∑ f ∈ A, if Disjoint i f then 1 else 0 := by
  rw [sum_boole]; rfl

theorem joint_sum (E : Finset (Finset V)) (x : V) (A : Finset (Finset V)) :
    ∑ f ∈ A, ∑ g ∈ A, (joint E x f g : ℤ) = ∑ i ∈ arms E x, (misses A i : ℤ)^2 := by
  have pair (f g : Finset V) : (joint E x f g : ℤ) =
      ∑ i ∈ arms E x, (if Disjoint i f then (1:ℤ) else 0) * (if Disjoint i g then 1 else 0) := by
    unfold joint
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases Disjoint i f <;> simp [*]
  simp_rw [pair, indicator, sq, sum_mul_sum]
  rw [sum_comm (s := arms E x)]
  exact sum_congr rfl fun f _ => sum_comm

theorem miss_sum (lin : Linear E) {A : Finset (Finset V)} (sub : A ⊆ kept E x) :
    ∑ i ∈ arms E x, (misses A i : ℤ) = ∑ f ∈ A, ((degree E x : ℤ) - meets E x f) := by
  simp_rw [indicator]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  have := joint_self lin (sub hf)
  unfold joint at this
  simp only [and_self] at this
  rw [sum_boole]
  omega

/-- Two kept edges that both miss some group and both meet another must intersect. -/
theorem forced (lin : Linear E) (free : CrownFree E) {f g : Finset V}
    (hf : f ∈ kept E x) (hg : g ∈ kept E x) (dis : Disjoint f g)
    (miss : 0 < joint E x f g) :
    joint E x f g + meets E x f + meets E x g = degree E x := by
  obtain ⟨ef, xf, _⟩ := kept_facts hf
  obtain ⟨eg, xg, _⟩ := kept_facts hg
  obtain ⟨j, hj⟩ := card_pos.mp miss
  obtain ⟨jx, jf, jg⟩ := mem_filter.mp hj
  obtain ⟨ej, xj⟩ := mem_filter.mp jx
  have never (i : Finset V) (hi : i ∈ arms E x) : ¬ (¬ Disjoint i f ∧ ¬ Disjoint i g) := by
    rintro ⟨a, b⟩
    obtain ⟨ei, xi⟩ := mem_filter.mp hi
    exact free i ei j ej f ef g eg (fun h => a (h ▸ jf))
      (fun h => xf (h.symm ▸ xi)) (fun h => xg (h.symm ▸ xi))
      (not_disjoint_iff.mpr ⟨x, xj, xi⟩) (fun d => a d.symm) (fun d => b d.symm) jf jg dis
  unfold meets joint
  rw [← support_card lin ef xf, ← support_card lin eg xg, add_assoc, ← card_union_of_disjoint]
  · rw [← filter_or]
    have : ((arms E x).filter fun i => ¬ Disjoint i f ∨ ¬ Disjoint i g) =
        (arms E x).filter fun i => ¬ (Disjoint i f ∧ Disjoint i g) := by
      apply filter_congr; intro i _; tauto
    rw [this]
    exact card_filter_add_card_filter_not _
  · rw [disjoint_filter]
    exact fun i hi a b => never i hi ⟨a, b⟩

theorem kernel_apart (lin : Linear E) (free : CrownFree E) (active : Active (degree E x))
    {f g : Finset V} (hf : f ∈ kept E x) (hg : g ∈ kept E x) (dis : Disjoint f g) :
    kernel E x f g ≤ 0 := by
  have a := (kept_facts hf).2.2
  have b := (kept_facts hg).2.2
  have c := forced lin free hf hg dis
  unfold kernel scale slack
  rcases active with h | h | h <;> rw [h] at a b c ⊢ <;> norm_num <;> grind

/-- At most four kept edges through y meet a given group not containing y. -/
theorem group_hits (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    {i : Finset V} (hi : i ∈ arms E x) (out : y ∉ i.erase x) :
    p E x y i ≤ t E x y ∧ t E x y ≤ p E x y i + 4 := by
  let S := arms (kept E x) y
  let A := S.filter fun h => ¬ Disjoint i h
  have facts {h : Finset V} (hh : h ∈ A) : h ∈ E ∧ y ∈ h ∧ x ∉ h ∧ ¬ Disjoint i h := by
    obtain ⟨hs, d⟩ := mem_filter.mp hh
    obtain ⟨hk, hy⟩ := mem_filter.mp hs
    exact ⟨(kept_facts hk).1, hy, (kept_facts hk).2.1, d⟩
  have few : A.card ≤ 4 := by
    have size : (i.erase x).card = 4 := by
      obtain ⟨he, hx⟩ := mem_filter.mp hi
      rw [card_erase_of_mem hx, uniform i he]
    rw [← size]
    apply inject_points lin (fun f hf => ⟨(facts hf).1, (facts hf).2.1⟩) out
    intro f hf d
    obtain ⟨z, zi, zf⟩ := not_disjoint_iff.mp (facts hf).2.2.2
    exact disjoint_left.mp d zf (mem_erase.mpr ⟨fun e => (facts hf).2.2.1 (e ▸ zf), zi⟩)
  have count : (S.filter (Disjoint i)).card + A.card = S.card :=
    card_filter_add_card_filter_not _
  change (S.filter (Disjoint i)).card ≤ S.card ∧ S.card ≤ (S.filter (Disjoint i)).card + 4
  omega

end Petals.Five
