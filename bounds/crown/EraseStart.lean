import crown.Weak

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {r : ℕ}

/-- An edge that meets S costs one incidence. When every vertex of S has
degree at most one, the number of such edges is at most |S|. -/
private theorem charge_leaves {B : Finset (Finset V)} {S : Finset V}
    (sub : B ⊆ E) (hits : ∀ e ∈ B, (S ∩ e).Nonempty)
    (low : ∀ x ∈ S, degree E x < 2) : B.card ≤ S.card := by
  calc
    _ = ∑ _e ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ e ∈ B, (S ∩ e).card := sum_le_sum fun e he => card_pos.mpr (hits e he)
    _ ≤ ∑ e ∈ E, (S ∩ e).card := sum_le_sum_of_subset sub
    _ = ∑ x ∈ S, degree E x := by
      simp only [degree, card_filter]
      rw [sum_comm]
      simp only [← card_filter, filter_mem_eq_inter]
    _ ≤ ∑ _x ∈ S, (1 : ℕ) := sum_le_sum fun x hx => Nat.le_of_lt_succ (low x hx)
    _ = _ := by simp

/-- With r ≥ 3, at least two points survive on each retained edge.
Two distinct original edges cannot have the same reduced image. -/
private theorem erase_injective {F : Finset (Finset V)} {H : Finset V}
    (lin : Linear E) (sub : F ⊆ E) (large : ∀ e ∈ F, 2 ≤ (e \ H).card) :
    Set.InjOn (fun e => e \ H) (↑F : Set (Finset V)) := by
  intro e he f hf eq
  change e \ H = f \ H at eq
  by_contra ne
  have common : e \ H ⊆ e ∩ f := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp (show x ∈ f \ H from eq ▸ hx)).1⟩
  have := (large e he).trans ((card_le_card common).trans (lin e (sub he) f (sub hf) ne))
  omega

variable [Fintype V]

/-- Remove all edges with an original degree-one vertex, then erase vertices
of original degree at least 2r. The reduced edge count loses no further edges,
and every removed edge pays for itself with a distinct non-high vertex. -/
theorem erase_start (hr : 3 ≤ r) (uniform : ∀ e ∈ E, e.card = r)
    (lin : Linear E) (free : CrownFree E) :
    ∃ (U : Finset V) (D : Finset (Finset V)) (O : Finset V → Finset V) (H : Finset V),
      Erasure D O H ∧
      (∀ e ∈ D, e ⊆ U ∧ r-1 ≤ e.card ∧ e.card ≤ r) ∧
      (∀ x, degree D x ≤ 2*r) ∧ D.card ≤ E.card ∧
      U.card + (E.card-D.card) ≤ Fintype.card V - highCount E r := by
  let H := univ.filter fun x => 2*r ≤ degree E x
  let U := (univ \ H).filter fun x => 2 ≤ degree E x
  let S := (univ \ H).filter fun x => ¬ 2 ≤ degree E x
  let F := E.filter fun e => ∀ x ∈ e, 2 ≤ degree E x
  have sub : F ⊆ E := filter_subset _ _
  have paid : (E \ F).card ≤ S.card := by
    apply charge_leaves (E := E) sdiff_subset
    · intro e he
      obtain ⟨he,hout⟩ := mem_sdiff.mp he
      have leaf : ¬ ∀ x ∈ e, 2 ≤ degree E x := fun h => hout (mem_filter.mpr ⟨he,h⟩)
      push Not at leaf
      obtain ⟨x,hx,dx⟩ := leaf
      have nh : x ∉ H := fun h => by have := (mem_filter.mp h).2; omega
      exact ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,nh⟩,dx.not_ge⟩,hx⟩⟩
    · exact fun x hx => lt_of_not_ge (mem_filter.mp hx).2
  have one (e : Finset V) (he : e ∈ F) : (e ∩ H).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxe,hxH⟩ := mem_inter.mp hx
    obtain ⟨hye,hyH⟩ := mem_inter.mp hy
    have dx := (mem_filter.mp hxH).2
    have dy := (mem_filter.mp hyH).2
    by_contra ne
    have := low_neighbors hr uniform lin free (sub he) (mem_filter.mp he).2
      hxe dx hye (Ne.symm ne)
    omega
  have width (e : Finset V) (he : e ∈ F) :
      r-1 ≤ (e \ H).card ∧ (e \ H).card ≤ r := by
    have a := card_sdiff_add_card_inter e H
    have b := uniform e (sub he)
    have c := one e he
    omega
  let cut (e : Finset V) := e \ H
  let D := F.image cut
  let O := Function.invFunOn cut (↑F : Set (Finset V))
  have lift (d : Finset V) (hd : d ∈ D) : O d ∈ F ∧ O d \ H = d :=
    Function.invFunOn_pos (mem_image.mp hd)
  have size : D.card = F.card :=
    card_image_of_injOn (erase_injective (H := H) lin sub fun e he =>
      (show 2 ≤ r-1 by omega).trans (width e he).1)
  have old : D.image O ⊆ E := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact sub (lift d hd).1
  have sys : Erasure D O H := {
    erase := fun d hd => (lift d hd).2
    one := fun d hd => one _ (lift d hd).1
    linear := fun e he f hf => lin e (old he) f (old hf)
    free := fun e he f hf g hg b hb => free e (old he) f (old hf) g (old hg) b (old hb)
  }
  refine ⟨U,D,O,H,sys,?_,?_,size.trans_le (card_le_card sub),?_⟩
  · intro d hd
    obtain ⟨he,eq⟩ := lift d hd
    refine ⟨?_, eq ▸ width _ he⟩
    intro x hx
    obtain ⟨hxe,hxH⟩ := sys.kept hd hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,(mem_filter.mp he).2 x hxe⟩
  · intro x
    by_cases h : x ∈ H
    · have empty : D.filter (x ∈ ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        obtain ⟨hd,hx⟩ := mem_filter.mp hd
        exact (sys.kept hd hx).2 h
      simp [degree,empty]
    · have cap : degree E x < 2*r := lt_of_not_ge fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
      refine le_trans ?_ cap.le
      apply card_le_card_of_injOn O
      · intro d hd
        obtain ⟨hd,hx⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨sub (lift d hd).1,(sys.kept hd hx).1⟩
      · intro d hd d' hd' eq
        exact by_contra fun ne =>
          sys.distinct (mem_filter.mp hd).1 (mem_filter.mp hd').1 ne eq
  · have split : U.card + S.card = (univ \ H).card :=
      card_filter_add_card_filter_not (s := univ \ H) (fun x => 2 ≤ degree E x)
    have total := card_sdiff_add_card_eq_card (subset_univ H)
    rw [card_univ] at total
    have count : highCount E r = H.card := rfl
    have removed := card_sdiff_add_card_eq_card sub
    omega

end Petals
