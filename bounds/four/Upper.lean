import four.Support

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V}

private theorem restricted_sum (A : Finset (Finset V)) (U : Finset V) :
    ∑ y ∈ U, degree A y = ∑ f ∈ A, (f ∩ U).card := by
  calc
    _ = ∑ y ∈ U, ∑ f ∈ A, if y ∈ f then (1:ℕ) else 0 := by simp [degree]
    _ = _ := by rw [sum_comm]; simp [inter_comm]

variable [Fintype V]

private theorem incidence_four {A : Finset (Finset V)} (u : ∀ f ∈ A, f.card = 4) :
    ∑ y, (degree A y : ℤ) = 4 * (A.card : ℤ) := by
  have n := restricted_sum A univ
  simp only [inter_univ, sum_const_nat u, Nat.mul_comm A.card] at n
  exact_mod_cast n

private theorem incidence_sum (E : Finset (Finset V)) (w : V → ℕ) :
    ∑ e ∈ E, ∑ x ∈ e, w x = ∑ x, degree E x * w x := by
  calc
    _ = ∑ e ∈ E, ∑ x : V, if x ∈ e then w x else 0 := by
      simp only [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
      rfl

private theorem squares_four {A : Finset (Finset V)} (u : ∀ f ∈ A, f.card = 4)
    (l : Linear A) (inter : ∀ f ∈ A, ∀ g ∈ A, ¬Disjoint f g) :
    ∑ y, (degree A y : ℤ)^2 = (A.card : ℤ) * (A.card + 3 : ℤ) := by
  have row (f : Finset V) (hf : f ∈ A) : ∑ y ∈ f, degree A y = A.card + 3 := by
    rw [restricted_sum, ← add_sum_erase _ _ hf, inter_self, u f hf]
    have each (g : Finset V) (hg : g ∈ A.erase f) : (g ∩ f).card = 1 := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hg
      obtain ⟨z,hz,hf'⟩ := not_disjoint_iff.mp (inter g mem f hf)
      exact le_antisymm (l g mem f hf ne) (card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,hf'⟩⟩)
    rw [sum_const_nat each, card_erase_of_mem hf, Nat.mul_one]
    have := card_pos.mpr (show A.Nonempty from ⟨f,hf⟩)
    omega
  have n := (incidence_sum A (degree A)).symm
  rw [sum_const_nat row] at n
  simp only [sq]
  exact_mod_cast n

private theorem tangent (z : ℤ) (a : ℤ) :
    (2*a+4)*z - z*(z+3) ≤ a*(a+1) := by
  have h : 0 ≤ (z-a)*(z-(a+1)) := by
    by_cases hz : z ≤ a
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  linarith only [h]

omit [Fintype V] in
private theorem exterior_hits (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    {y : V} (out : y ∉ neighbors E x) {i : Finset V} (hi : i ∈ arms E x) :
    p E x y i ≤ t E x y ∧ t E x y ≤ p E x y i + 3 := by
  exact arm_hits uniform lin hi (fun hy => out (mem_biUnion.mpr ⟨i,hi,hy⟩))

private theorem exterior_bound {I : Type*} (A : Finset I) (a : I → ℕ) (n : ℕ)
    (size : A.card = 6) (total : ∑ i ∈ A, a i = 3*n)
    (hits : ∀ i ∈ A, a i ≤ n ∧ n ≤ a i + 3) :
    0 ≤ 6*(∑ i ∈ A, (a i : ℤ)) - 9*(n:ℤ) - ∑ i ∈ A, (a i : ℤ)^2 := by
  have bound (i : I) (hi : i ∈ A) :
      (a i : ℤ)^2 ≤ (2*(n:ℤ)-3)*a i + (3*n - (n:ℤ)^2) := by
    obtain ⟨lo,up⟩ := hits i hi
    have h : 0 ≤ ((n:ℤ)-a i)*(3-((n:ℤ)-a i)) :=
      Int.mul_nonneg (by omega) (by omega)
    linarith only [h]
  have s := sum_le_sum bound
  have h : ∑ i ∈ A, (a i : ℤ) = 3*(n:ℤ) := by exact_mod_cast total
  rw [sum_add_distrib, ← mul_sum, h, sum_const, nsmul_eq_mul, size] at s
  rw [h]
  rw [show ((6:ℕ):ℤ) = 6 by rfl] at s
  linarith only [s]

private def first (E : Finset (Finset V)) (x y : V) : ℤ :=
  ∑ i ∈ arms E x, (p E x y i : ℤ)
private def second (E : Finset (Finset V)) (x y : V) : ℤ :=
  ∑ i ∈ arms E x, (p E x y i : ℤ)^2

/-- Sum the tangent inequality over arms, using the two degree moments of
each intersecting family of retained edges that avoid an arm. -/
private theorem all_moments (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (inter : ∀ i ∈ arms E x, ∀ f ∈ avoiding E x i, ∀ g ∈ avoiding E x i, ¬Disjoint f g)
    (a : ℤ) :
    (2*a+4)*(∑ y, first E x y) - 4*(∑ y, second E x y) ≤
      (degree E x : ℤ) * (4*(a*(a+1))) := by
  unfold first second
  rw [sum_comm, sum_comm (s := univ) (t := arms E x), mul_sum, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ arms E x, 4*(a*(a+1)) := by
      apply sum_le_sum
      intro i hi
      have sub : avoiding E x i ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
      have rule : ∀ f ∈ avoiding E x i, f.card = 4 := fun f hf => uniform f (sub hf)
      have weak : Linear (avoiding E x i) := fun _ h _ g => lin _ (sub h) _ (sub g)
      unfold p
      rw [incidence_four rule,squares_four rule weak (inter i hi)]
      linarith only [tangent (avoiding E x i).card a]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

omit [Fintype V] in
private theorem exterior_size (uniform : ∀ h ∈ E, h.card = 4) {y : V}
    (out : y ∉ neighbors E x) {f : Finset V} (hf : f ∈ (kept E x).filter (y ∈ ·)) :
    degree E x ≤ (f ∩ neighbors E x).card + 3 ∧ (f ∩ neighbors E x).card ≤ 3 := by
  obtain ⟨hk,hy⟩ := mem_filter.mp hf
  obtain ⟨he,_,s⟩ := mem_filter.mp hk
  have sub : f ∩ neighbors E x ⊆ f.erase y := by
    intro z hz
    obtain ⟨zf,zy⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun e => out (e ▸ zy),zf⟩
  have n := card_le_card sub
  rw [card_erase_of_mem hy,uniform f he] at n
  exact ⟨s,n⟩

private theorem total_first
    (uniform : ∀ h ∈ E, h.card = 4)
    (lin : Linear E) (x : V) :
    (∑ y, first E x y) + 4*(∑ y ∈ neighbors E x, (t E x y : ℤ)) =
     (degree E x : ℤ) * (∑ y, (t E x y : ℤ)) := by
  have counted :
      ∑ y, ∑ f ∈ (kept E x).filter (y ∈ ·), (f ∩ neighbors E x).card =
      4 * (∑ y ∈ neighbors E x, t E x y) := by
    simp only [sum_filter]
    rw [sum_comm]
    unfold t
    rw [restricted_sum,mul_sum]
    apply sum_congr rfl
    intro f hf
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, Nat.cast_id,
      uniform f (mem_filter.mp hf).1]
  have n := sum_congr (s₁ := univ) rfl (fun y _ => sum_p lin x y)
  rw [sum_add_distrib, counted, ← mul_sum] at n
  unfold first
  exact_mod_cast n

theorem upper (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (dx : degree E x = 6 ∨ degree E x = 7) :
    (∑ y ∈ neighbors E x, cost E x y) ≤ (degree E x : ℤ)*quota (degree E x) := by
  have bound := all_moments uniform lin (fun _ hi => avoiding_inter uniform lin free dx hi)
  rcases dx with six|seven
  · -- Move six units per incidence in the neighborhood out of the weight.
    -- The adjusted weight is nonnegative outside, so we can sum over all points.
    let w (y : V) := 6*first E x y - 9*(t E x y : ℤ) - second E x y
    have ext (y : V) (_ : y ∈ univ) (out : y ∉ neighbors E x) : 0 ≤ w y := by
      apply exterior_bound (arms E x) (p E x y) (t E x y) six _
        (fun _ hi => exterior_hits uniform lin out hi)
      have eq := sum_p lin x y
      have small (f : Finset V) (hf : f ∈ (kept E x).filter (y ∈ ·)) :
          (f ∩ neighbors E x).card = 3 := by
        have := exterior_size uniform out hf
        omega
      rw [sum_const_nat small,six] at eq
      change _ + t E x y * 3 = _ at eq
      omega
    have extSum := sum_le_sum_of_subset_of_nonneg (subset_univ (neighbors E x)) ext
    have decomp (y : V) (_ : y ∈ neighbors E x) : cost E x y = w y + 6*(t E x y : ℤ) := by
      unfold cost
      simp only [ite_eq_left six]
      unfold w first second
      ring
    rw [sum_congr rfl decomp,sum_add_distrib,← mul_sum]
    apply (add_le_add_left extSum _).trans
    unfold w
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    have b := bound 7
    have total := total_first uniform lin x
    have cast : (degree E x : ℤ) = 6 := by omega
    rw [cast] at total
    rw [quota,ite_eq_left six]
    linarith only [b,total]
  · have full (y : V) : first E x y = 3*(t E x y : ℤ) := by
      have eq := sum_p lin x y
      have size (f : Finset V) (hf : f ∈ (kept E x).filter (y ∈ ·)) :
          (f ∩ neighbors E x).card = 4 := by
        obtain ⟨he,_,le⟩ := mem_filter.mp (mem_filter.mp hf).1
        have up := card_le_card (inter_subset_left (s₁ := f) (s₂ := neighbors E x))
        rw [uniform f he] at up
        omega
      rw [sum_const_nat size,seven] at eq
      change _ + t E x y * 4 = _ at eq
      have total : ∑ i ∈ arms E x, p E x y i = 3*t E x y := by omega
      unfold first
      exact_mod_cast total
    have ext (y : V) (_ : y ∈ univ) (out : y ∉ neighbors E x) : 0 ≤ cost E x y := by
      have no : (kept E x).filter (y ∈ ·) = ∅ := by
        refine filter_eq_empty_iff.mpr fun f hf hy => ?_
        have := exterior_size uniform out (mem_filter.mpr ⟨hf,hy⟩ : f ∈ (kept E x).filter (y ∈ ·))
        omega
      have zero (i : Finset V) : p E x y i = 0 := by
        have sub := filter_subset_filter (fun f => y ∈ f)
          (show avoiding E x i ⊆ kept E x from filter_subset _ _)
        unfold p degree
        have h := card_le_card sub
        rw [no,card_empty] at h
        exact Nat.eq_zero_of_le_zero h
      simp [cost,zero,t,degree,no]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (neighbors E x)) ext).trans
    have eq (y : V) (_ : y ∈ univ) : cost E x y = 5*first E x y - second E x y := by
      rw [full]
      unfold cost
      simp only [ite_eq_right (by omega : degree E x ≠ 6)]
      unfold second
      ring
    rw [sum_congr rfl eq,sum_sub_distrib,← mul_sum,quota,ite_eq_right (by omega : degree E x ≠ 6)]
    linarith only [bound 8]
end Petals.Four
