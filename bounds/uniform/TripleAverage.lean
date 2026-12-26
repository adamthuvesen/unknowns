import uniform.Triple
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

variable {O : Finset (Finset V)} {S : Finset V}

theorem triple_neighbors (unif : ∀ i ∈ E, i.card = 3)
    (lin : Linear E) (free : CrownFree E) (P : Partition 2 E O S) (hx : x ∈ S) :
    ∑ y ∈ pts O x, (2/3 - pay 2 E y) ≤ ((pts O x).card : ℚ)*(pay 2 E x - 2/3) := by
  have sm := P.bounded x hx
  by_cases dx : degree E x = 5
  · have eq : pts O x = pts E x := by rw [pts,pts,P.sub_arms hx (by omega)]
    have n : ∀ y ∈ pts E x, degree E y ≤ 5 :=
      fun y hy => P.bounded y (P.pts_sub x (eq.symm ▸ hy))
    have strong := triple_payment unif lin free dx n
    have d : pay 2 E x = 3/5 := by unfold pay; rw [dx]; norm_num
    rw [eq,d,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at strong
    linarith
  calc
    _ ≤ ∑ _ ∈ pts O x, (pay 2 E x - 2/3) := by
      apply sum_le_sum
      intro y hy
      have up := P.bounded y (P.pts_sub x hy)
      obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
      obtain ⟨io,xi⟩ := mem_filter.mp hi
      have px := degree_ge (P.sub io) xi
      have py := degree_ge (P.sub io) (mem_of_mem_erase yi)
      have a : 3/4 ≤ pay 2 E x := by
        unfold pay
        have xd : (degree E x : ℚ) ≤ 4 := by exact_mod_cast (show degree E x ≤ 4 by omega)
        apply (le_div_iff₀ (show 0 < (degree E x : ℚ) by exact_mod_cast px)).mpr
        norm_num
        linarith
      have b : 3/5 ≤ pay 2 E y := by
        unfold pay
        have yd : (degree E y : ℚ) ≤ 5 := by exact_mod_cast (show degree E y ≤ 5 by omega)
        apply (le_div_iff₀ (show 0 < (degree E y : ℚ) by exact_mod_cast py)).mpr
        norm_num
        linarith
      linarith
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem triple_ordinary (unif : ∀ i ∈ E, i.card = 3)
    (lin : Linear E) (free : CrownFree E) (P : Partition 2 E O S) :
    (O.card : ℚ)*3*(2/3) ≤ ∑ e ∈ O, ∑ x ∈ S ∩ e, pay 2 E x := by
  have law := sum_le_sum (s := S) fun _ hx => triple_neighbors unif lin free P hx
  rw [pts_flip O S P.pts_sub] at law
  have u : ∀ i ∈ O, i.card = 2+1 := fun i hi => unif i (P.sub hi)
  have l : Linear O := fun a ha b hb => lin a (P.sub ha) b (P.sub hb)
  simp only [pts_card u l,Nat.cast_mul] at law
  have rev : ∑ x ∈ S, (degree O x : ℚ)*(2/3 - pay 2 E x) ≤ 0 := by
    have eq (x : V) : ((degree O x : ℚ)*↑(2:ℕ))*(2/3 - pay 2 E x) =
        2*((degree O x : ℚ)*(2/3 - pay 2 E x)) := by ring
    have eq' (x : V) : ((degree O x : ℚ)*↑(2:ℕ))*(pay 2 E x - 2/3) =
        -(2:ℚ)*((degree O x : ℚ)*(2/3 - pay 2 E x)) := by ring
    simp only [eq,eq',← mul_sum] at law
    linarith
  rw [← inc_sum O S (fun x => 2/3 - pay 2 E x)] at rev
  have norm (e : Finset V) (he : e ∈ O) : ∑ _ ∈ S ∩ e, (2/3 : ℚ) = 3*(2/3) := by
    rw [inter_eq_right.mpr (P.ordinary _ he),sum_const,nsmul_eq_mul,u _ he]
    norm_num
  simp only [sum_sub_distrib] at rev
  rw [sum_congr rfl norm,sum_const,nsmul_eq_mul] at rev
  linarith

end Uniform
