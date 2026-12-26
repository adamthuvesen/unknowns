import uniform.Average
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

theorem degree_mono {F : Finset (Finset V)} (sf : F ⊆ E) (x : V) :
    degree F x ≤ degree E x :=
  card_le_card (filter_subset_filter _ sf)

theorem leaves {F : Finset (Finset V)} {C : Finset V}
    (sub : F ⊆ E) (hit : ∀ i ∈ F, (C ∩ i).Nonempty)
    (low : ∀ y ∈ C, degree E y < 2) : F.card ≤ C.card := by
  calc
    _ = ∑ _ ∈ F, 1 := by simp
    _ ≤ T C F := sum_le_sum fun i hi => one_le_card.mpr (hit i hi)
    _ = ∑ y ∈ C, degree F y := (sum_deg C F).symm
    _ ≤ ∑ _ ∈ C, 1 := sum_le_sum fun y hy =>
      (degree_mono sub y).trans (Nat.le_of_lt_succ (low y hy))
    _ = _ := by simp

variable [Fintype V]

theorem finite_succ (hq : 2 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (lin : Linear E) (free : CrownFree E)
    (ordinaryPay : ∀ {F O : Finset (Finset V)} {S : Finset V}, (∀ i ∈ F, i.card = q+1) →
      Linear F → CrownFree F → Partition q F O S →
      (O.card : ℚ)*((q : ℚ)+1)*(2/3) ≤ ∑ e ∈ O, ∑ x ∈ S ∩ e, pay q F x) :
    2 * E.card ≤ 3 * (Fintype.card V - highCount E (q+1)) := by
  let M := univ.filter (fun y : V => 2*(q+1) ≤ degree E y)
  let U := univ \ M
  let S := U.filter (fun y => 2 ≤ degree E y)
  let C := U \ S
  let F := E.filter (fun i => ∀ y ∈ i, 2 ≤ degree E y)
  let O := F.filter (fun i => i ⊆ S)
  have fsub : F ⊆ E := filter_subset _ _
  have ssub : S ⊆ U := filter_subset _ _
  have msub : M ⊆ univ := subset_univ M
  have ordinary {a : V} (ha : degree E a < 2*(q+1)) : a ∈ U :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => ha.not_ge (mem_filter.mp h).2⟩
  have small {a : V} (ha : a ∈ S) : degree E a < 2*(q+1) := by
    have ne := (mem_sdiff.mp (ssub ha)).2
    exact lt_of_not_ge fun h => ne (mem_filter.mpr ⟨mem_univ _,h⟩)
  have removed : (E \ F).card ≤ C.card := by
    apply leaves (E := E) sdiff_subset
    · intro i hi
      obtain ⟨ie,out⟩ := mem_sdiff.mp hi
      have fail : ¬ ∀ a ∈ i, 2 ≤ degree E a := fun h => out (mem_filter.mpr ⟨ie,h⟩)
      push Not at fail
      obtain ⟨a,ai,leaf⟩ := fail
      exact ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ordinary (by omega),
        fun h => leaf.not_ge (mem_filter.mp h).2⟩,ai⟩⟩
    · intro y hy
      obtain ⟨uy,ny⟩ := mem_sdiff.mp hy
      exact lt_of_not_ge fun h => ny (mem_filter.mpr ⟨uy,h⟩)
  have P : Partition q F O S := by
    refine ⟨filter_subset _ _, ?_,fun _ he => (mem_filter.mp he).2,?_⟩
    · intro a ha
      exact (degree_mono fsub a).trans (by have := small ha; omega)
    intro e he no
    have ns : ¬ e ⊆ S := fun h => no (mem_filter.mpr ⟨he,h⟩)
    obtain ⟨a,ae,na⟩ := not_subset.mp ns
    obtain ⟨ee,leafless⟩ := mem_filter.mp he
    have high : 2*(q+1) ≤ degree E a :=
      le_of_not_gt fun h => na (mem_filter.mpr ⟨ordinary h,leafless a ae⟩)
    refine ⟨a,ae,na,?_⟩
    intro b hb
    obtain ⟨ne,be⟩ := mem_erase.mp hb
    have low := low_neighbors (by omega : 3 ≤ q+1) unif lin free ee leafless ae high be ne
    exact ⟨mem_filter.mpr ⟨ordinary (by omega),leafless b be⟩,(degree_mono fsub b).trans low⟩
  have linF : Linear F := fun i hi j hj => lin i (fsub hi) j (fsub hj)
  have freeF : CrownFree F := fun i hi j hj f hf g hg =>
    free i (fsub hi) j (fsub hj) f (fsub hf) g (fsub hg)
  have u : ∀ i ∈ F, i.card = q+1 := fun i hi => unif i (fsub hi)
  have bound := partition_bound hq u P (ordinaryPay u linF freeF P)
  have ecount := card_sdiff_add_card_eq_card fsub
  have ccount : C.card + S.card = U.card := card_sdiff_add_card_eq_card ssub
  have ucount : U.card = Fintype.card V - highCount E (q+1) := by
    rw [show U = univ \ M from rfl,card_sdiff_of_subset msub,card_univ]
    rfl
  omega

/-- Uniform bound for linear r-uniform hypergraphs without a 3-crown.
Only vertices lying on fewer than 2r edges count toward the bound. -/
theorem three_halves {r : ℕ} (hr : 5 ≤ r) (uniform : ∀ e ∈ E, e.card = r)
    (lin : Linear E) (free : CrownFree E) :
    2 * E.card ≤ 3 * (Fintype.card V - highCount E r) := by
  cases r with
  | zero => omega
  | succ q =>
    apply finite_succ (by omega) uniform lin free
    intro F O S u l c P
    exact pay_ordinary (by omega) u l c P

#print axioms three_halves
end Uniform

open Lean in
run_elab
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``Uniform.three_halves do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
