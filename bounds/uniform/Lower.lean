import uniform.Groups
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

def meet (i : Finset V) (F : Finset (Finset V)) := F.filter fun a => ¬ Disjoint i a
def miss (f : Finset V) (F : Finset (Finset V)) := F.filter fun a => Disjoint f a

theorem meet_count (lin : Linear E) (hi : i ∈ arms E x) {F : Finset (Finset V)}
    (sub : F ⊆ away E x) : (meet i F).card = ∑ y ∈ i.erase x, degree F y := by
  rw [sum_deg]
  unfold T k meet
  rw [card_filter]
  exact sum_congr rfl fun _ hg => (group_hit lin hi (sub hg)).symm

theorem A_eq (lin : Linear E) (x : V) :
    A E x = ∑ i ∈ arms E x, ∑ f ∈ meet i (away E x),
      ∑ y ∈ i.erase x, degree (miss f (away E x)) y := by
  have eq (f g : Finset V) : Afg E x f g =
      ∑ i ∈ arms E x, if ¬ Disjoint i f then
        (if Disjoint f g then if ¬ Disjoint i g then 1 else 0 else 0) else 0 := by
    unfold Afg
    split
    next =>
      have is : suppt E x f ∩ suppt E x g =
          (((arms E x).filter (fun i => ¬ Disjoint i f)).filter (fun i => ¬ Disjoint i g)) := by
        ext i
        simp [suppt,and_left_comm,and_comm]
      rw [is,card_filter,sum_filter]
    next => simp
  unfold A
  simp only [eq]
  calc
    _ = ∑ i ∈ arms E x, ∑ f ∈ away E x, ∑ g ∈ away E x, if ¬ Disjoint i f then
        (if Disjoint f g then if ¬ Disjoint i g then 1 else 0 else 0) else 0 := by
          conv_lhs => arg 2; ext f; rw [sum_comm]
          rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      unfold meet
      rw [sum_filter]
      apply sum_congr rfl
      intro f _
      rw [← meet_count lin hi (show miss f (away E x) ⊆ away E x from filter_subset _ _)]
      unfold meet miss
      rw [card_filter,sum_filter]
      split
      next => simp
      next => simp

theorem miss_lower (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E)
    (hi : i ∈ arms E x) (hf : f ∈ meet i (away E x)) (hy : y ∈ i.erase x)
    (ny : y ∉ f) : h q (degree E y) ≤ (degree (miss f (away E x)) y : ℚ) := by
  obtain ⟨fa,fi⟩ := mem_filter.mp hf
  obtain ⟨ie,xi⟩ := mem_filter.mp hi
  obtain ⟨yx,yi⟩ := mem_erase.mp hy
  let W := (E.filter (y ∈ ·)).filter fun g => ¬Disjoint f g
  have witness (g : Finset V) : ∃ t, g ∈ W → t ∈ f ∧ t ∈ g := by
    by_cases hg : g ∈ W
    · obtain ⟨a,af,ag⟩ := not_disjoint_iff.mp (mem_filter.mp hg).2
      exact ⟨a,fun _ => ⟨af,ag⟩⟩
    · exact ⟨y,fun h => (hg h).elim⟩
  choose o ho using witness
  have bound : W.card ≤ f.card := by
    apply card_le_card_of_injOn o (fun g hg => (ho g hg).1)
    intro a ha b hb eq
    obtain ⟨ae,ya⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨be,yb⟩ := mem_filter.mp (mem_filter.mp hb).1
    by_contra ab
    exact lin.excludes ae be (Ne.symm ab) ya (ho a ha).2 yb
      (fun e => ny (e.symm ▸ (ho a ha).1)) (eq.symm ▸ (ho b hb).2)
  have incl : (E.filter (y ∈ ·)).filter (Disjoint f) ⊆
      (miss f (away E x)).filter (y ∈ ·) := by
    intro a ha
    obtain ⟨ay,dis⟩ := mem_filter.mp ha
    obtain ⟨ae,ya⟩ := mem_filter.mp ay
    have ne : a ≠ i := fun e => fi (e ▸ dis.symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨ae,lin.excludes ie ae ne yi xi ya yx⟩,dis⟩,ya⟩
  have count : degree E y ≤ degree (miss f (away E x)) y + (q+1) := by
    have s := card_filter_add_card_filter_not (s := E.filter (y ∈ ·)) (Disjoint f)
    rw [unif _ (mem_filter.mp fa).1] at bound
    exact s.ge.trans (Nat.add_le_add (card_le_card incl) bound)
  unfold h
  rw [sub_le_iff_le_add]
  exact_mod_cast count

theorem meet_deg (E : Finset (Finset V)) (hy : y ∈ i.erase x) :
    degree (meet i (away E x)) y = degree (away E x) y := by
  unfold degree
  congr 1
  ext f
  simp only [meet,mem_filter]
  constructor
  · exact fun ⟨⟨hf,_⟩,yf⟩ => ⟨hf,yf⟩
  · exact fun ⟨hf,yf⟩ => ⟨⟨hf,not_disjoint_iff.mpr ⟨y,mem_of_mem_erase hy,yf⟩⟩,yf⟩

def H (q : ℕ) (E : Finset (Finset V)) (x : V) (i : Finset V) :=
  ∑ y ∈ i.erase x, h q (degree E y)

theorem deg_sub (lin : Linear E) (hi : i ∈ arms E x) (hy : y ∈ i.erase x) (q : ℕ) :
    (degree (away E x) y : ℚ) = q + h q (degree E y) := by
  have c : (degree (away E x) y : ℚ) + 1 = degree E y := by exact_mod_cast degree_minus lin hi hy
  unfold h
  linarith

theorem meet_size (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E)
    (hi : i ∈ arms E x) : ((meet i (away E x)).card : ℚ) = (q : ℚ)^2 + H q E x i := by
  rw [meet_count lin hi (Subset.refl _),Nat.cast_sum]
  calc
    _ = ∑ y ∈ i.erase x, ((q : ℚ) + h q (degree E y)) :=
      sum_congr rfl fun _ hy => deg_sub lin hi hy q
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,arm_size unif hi,sq]; rfl

theorem lower_group (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (hi : i ∈ arms E x) :
    H q E x i ^ 2 + (((q : ℚ)^2 - q) * H q E x i -
      ∑ y ∈ i.erase x, h q (degree E y)^2) ≤
    ∑ f ∈ meet i (away E x), ∑ y ∈ i.erase x, (degree (miss f (away E x)) y : ℚ) := by
  let W := meet i (away E x)
  let a := fun y => h q (degree E y)
  calc
    _ = ∑ y ∈ i.erase x, ((W.card : ℚ)*a y - ((q : ℚ)+a y) * a y) := by
      unfold W a
      rw [meet_size unif lin hi]
      simp only [add_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,← sq,H]
      ring
    _ = ∑ f ∈ W, ∑ y ∈ i.erase x, (a y - if y ∈ f then a y else 0) := by
      rw [sum_comm (s := W)]
      apply sum_congr rfl
      intro y hy
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
      have eq : ((W.filter (y ∈ ·)).card : ℚ) = q + a y :=
        (congrArg (fun z : ℕ => (z : ℚ)) (meet_deg E hy)).trans (deg_sub lin hi hy q)
      rw [eq]
    _ ≤ _ := by
      apply sum_le_sum
      intro f hf
      apply sum_le_sum
      intro y hy
      split
      · rw [sub_self]; exact Nat.cast_nonneg _
      next no => rw [sub_zero]; exact miss_lower unif lin hi hf hy no

end Uniform
