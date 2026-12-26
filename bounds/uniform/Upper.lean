import uniform.Groups
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

theorem two_hits (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (free : CrownFree E)
    (big : q+3 ≤ degree E x) (hf : f ∈ away E x) :
    ((away E x).filter (fun g => 0 < Afg E x f g)).card ≤ q^2 := by
  let J := arms E x \ suppt E x f
  have large : 1 < J.card := by
    have le := k_le unif hf
    rw [k_eq lin hf] at le
    unfold J
    rw [card_sdiff_of_subset (show suppt E x f ⊆ arms E x from filter_subset _ _)]
    change 1 < degree E x - _
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp large
  obtain ⟨ia,im⟩ := mem_sdiff.mp hi
  obtain ⟨ja,jm⟩ := mem_sdiff.mp hj
  let H := (away E x).filter (fun g => 0 < Afg E x f g)
  have both (g : Finset V) (hg : g ∈ H) : ∃ t : V × V, t ∈ i.erase x ×ˢ j.erase x ∧
      t.1 ∈ g ∧ t.2 ∈ g := by
    obtain ⟨ga,pos⟩ := mem_filter.mp hg
    have hit (a : Finset V) (ha : a ∈ arms E x) (miss : a ∉ suppt E x f) :
        ∃ y ∈ a.erase x, y ∈ g := by
      have m := (mem_union.mp ((cover free hf ga pos).symm ▸ ha : a ∈ suppt E x f ∪ suppt E x g)).resolve_left miss
      obtain ⟨v,va,vg⟩ := not_disjoint_iff.mp (mem_filter.mp m).2
      exact ⟨v,mem_erase.mpr ⟨fun eq => (mem_filter.mp ga).2 (eq ▸ vg),va⟩,vg⟩
    obtain ⟨u,ui,ug⟩ := hit i ia im
    obtain ⟨v,vj,vg⟩ := hit j ja jm
    exact ⟨(u,v),mem_product.mpr ⟨ui,vj⟩,ug,vg⟩
  have choosePair (g : Finset V) : ∃ t : V × V, g ∈ H →
      t ∈ i.erase x ×ˢ j.erase x ∧ t.1 ∈ g ∧ t.2 ∈ g := by
    by_cases hg : g ∈ H
    · obtain ⟨t,ht⟩ := both g hg
      exact ⟨t,fun _ => ht⟩
    · exact ⟨(x,x),fun h => (hg h).elim⟩
  choose pair hp using choosePair
  calc
    H.card ≤ (i.erase x ×ˢ j.erase x).card := by
      apply card_le_card_of_injOn pair (fun g hg => (hp g hg).1)
      intro a ha b hb eq
      obtain ⟨m,ua,va⟩ := hp a ha
      obtain ⟨_,ub,vb⟩ := hp b hb
      rw [← eq] at ub vb
      obtain ⟨ui,vj⟩ := mem_product.mp m
      have diff : (pair a).1 ≠ (pair a).2 := fun e =>
        disjoint_left.mp (groups_disj lin x ia ja ne) ui (e.symm ▸ vj)
      by_contra ab
      exact lin.excludes (mem_filter.mp (mem_filter.mp ha).1).1
        (mem_filter.mp (mem_filter.mp hb).1).1 (Ne.symm ab) ua va ub diff vb
    _ = _ := by rw [card_product,arm_size unif ia,arm_size unif ja,sq]

theorem row_upper (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (free : CrownFree E)
    (big : q+3 ≤ degree E x) (hf : f ∈ away E x) :
    (∑ g ∈ away E x, Afg E x f g) ≤ q^2 * (k (pts E x) f + (q+1) - degree E x) := by
  let H := (away E x).filter (fun g => 0 < Afg E x f g)
  calc
    _ = ∑ g ∈ H, Afg E x f g := by
      unfold H
      rw [sum_filter]
      apply sum_congr rfl
      intro g _
      split <;> omega
    _ ≤ ∑ _ ∈ H, (k (pts E x) f + (q+1) - degree E x) := by
      apply sum_le_sum
      intro g hg
      obtain ⟨ga,pos⟩ := mem_filter.mp hg
      have := pair_eq lin free hf ga pos
      have := k_le unif ga
      omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (two_hits unif lin free big hf)

theorem p_range {d : ℕ} (big : q+3 ≤ d) (low : d ≤ 2*q+1) :
    0 < p q d ∧ p q d < 1 ∧ p q d * ((q : ℚ)+1) = h q d := by
  have hi : (q : ℚ)+3 ≤ d := by exact_mod_cast big
  have lo : (d : ℚ) ≤ 2*q+1 := by exact_mod_cast low
  have pos : 0 < (q : ℚ)+1 := by positivity
  unfold p h
  exact ⟨div_pos (by linarith) pos,(div_lt_iff₀ pos).mpr (by linarith),div_mul_cancel₀ _ pos.ne'⟩

theorem scalar_row {d a : ℕ} (big : q+3 ≤ d) (low : d ≤ 2*q+1) (le : a ≤ q+1) :
    ((q : ℚ)+1) * ((a + (q+1) - d : ℕ) : ℚ) ≤
    (1-p q d)*((q : ℚ)+1)*a - min (p q d) (1-p q d)*(((q : ℚ)+1)*a - a^2 : ℚ) := by
  have la : (a : ℚ) ≤ q+1 := by exact_mod_cast le
  have an : 0 ≤ (a : ℚ) := by positivity
  obtain ⟨pp,pl,eq⟩ := p_range big low
  let t := min (p q d) (1 - p q d)
  have ge : 0 ≤ t := le_min pp.le (sub_nonneg.mpr pl.le)
  have gl : t ≤ 1 - p q d := min_le_right _ _
  have gr : t ≤ p q d := min_le_left _ _
  by_cases ha : d ≤ a + (q+1)
  · rw [Nat.cast_sub ha]
    push_cast
    have l : t * a ≤ h q d := (mul_le_mul gr la an pp.le).trans eq.le
    unfold h at l eq
    change _ ≤ _ - t * _
    linarith only [mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr l), congrArg (fun w : ℚ => w * a) eq]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    change _ ≤ _ - t * _
    linarith only [mul_nonneg (sub_nonneg.mpr gl) (mul_nonneg (show 0 ≤ (q : ℚ)+1 by positivity) an),
      mul_nonneg ge (sq_nonneg (a : ℚ))]

theorem A_upper (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (free : CrownFree E)
    (big : q+3 ≤ degree E x) (low : degree E x ≤ 2*q+1) :
    ((q : ℚ)+1)*A E x ≤ (q : ℚ)^2 *
      ((1-p q (degree E x))*((q : ℚ)+1)*T (pts E x) (away E x) -
        min (p q (degree E x)) (1-p q (degree E x)) *
        (((q : ℚ)+1)*T (pts E x) (away E x) - L (pts E x) (away E x))) := by
  simp only [A,T,L,Nat.cast_sum,Nat.cast_pow,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro f hf
  have d := Nat.cast_le (α := ℚ) |>.mpr (row_upper unif lin free big hf)
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at d
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left d (show 0 ≤ (q : ℚ)+1 by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalar_row big low (k_le unif hf)) (sq_nonneg _)

theorem A_pair (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (free : CrownFree E)
    (big : q+3 ≤ degree E x) (low : degree E x ≤ 2*q+1) :
    ((q : ℚ)+1)*A E x ≤ (1-p q (degree E x))*B (pts E x) (away E x) := by
  obtain ⟨_,pl,eq⟩ := p_range big low
  simp only [A,B,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro f hf
  apply sum_le_sum
  intro g hg
  by_cases pos : 0 < Afg E x f g
  · have rel := pair_eq lin free hf hg pos
    have dis : Disjoint f g := by
      unfold Afg at pos
      split at pos
      · assumption
      · omega
    rw [ite_eq_left dis,Nat.cast_mul]
    have rel' : (Afg E x f g : ℚ) + degree E x =
        k (pts E x) f + (k (pts E x) g : ℚ) := by exact_mod_cast rel
    have le {a} (ha : a ∈ away E x) : 0 ≤ (q : ℚ)+1-k (pts E x) a := by
      apply sub_nonneg.mpr; exact_mod_cast k_le unif ha
    have lf := le hf
    have lg := le hg
    have non := mul_nonneg (sub_nonneg.mpr pl.le) (mul_nonneg lf lg)
    have posp := (p_range big low).1
    unfold h at eq
    linarith only [non, mul_nonneg posp.le (mul_nonneg (show 0 ≤ (q : ℚ)+1 by positivity) (add_nonneg lf lg)),
      congrArg (fun w : ℚ => w*((q : ℚ)+1)) eq, congrArg (fun w : ℚ => w*((q : ℚ)+1)) rel']
  · rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr pl.le) (Nat.cast_nonneg _)
end Uniform
