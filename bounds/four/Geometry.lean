import four.Support

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {H : Finset V}
  {P : Finset (Finset V)} {a b x : V} {e f g : Finset V}

/-- A point together with all the points that share an edge with it. -/
def closed (E : Finset (Finset V)) (a : V) := insert a (neighbors E a)

/-- Each block consists of nine affine points and four direction points in H.
Every affine point sees exactly its block. Thus the affine parts partition the
points outside H, and every pair in a block with an affine endpoint has a line.
Linearity gives uniqueness, and one direction per edge gives parallel classes. -/
structure Blocks (E : Finset (Finset V)) (H : Finset V) (P : Finset (Finset V)) : Prop where
  direction : ∀ e ∈ E, (e ∩ H).card = 1
  points : ∀ p ∈ P, (p \ H).card = 9
  directions : ∀ p ∈ P, (p ∩ H).card = 4
  cover : ∀ a ∉ H, ∃ p ∈ P, a ∈ p
  incidence : ∀ p ∈ P, ∀ a ∈ p, a ∉ H → closed E a = p

/-- Direction points can be shared freely, each by at least three planes. -/
structure Assembly (E : Finset (Finset V)) (H : Finset V) (P : Finset (Finset V)) : Prop
    extends Blocks E H P where
  shared : ∀ x ∈ H, 3 ≤ (P.filter (x ∈ ·)).card

theorem mem_neighbors : b ∈ neighbors E a ↔ b ≠ a ∧ ∃ e ∈ E, a ∈ e ∧ b ∈ e := by
  constructor
  · intro h
    obtain ⟨e,he,hb⟩ := mem_biUnion.mp h
    exact ⟨(mem_erase.mp hb).1,e,(mem_filter.mp he).1,(mem_filter.mp he).2,
      mem_of_mem_erase hb⟩
  · rintro ⟨ne,e,he,ha,hb⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,ha⟩,mem_erase.mpr ⟨ne,hb⟩⟩

theorem subset_closed (he : e ∈ E) (ha : a ∈ e) : e ⊆ closed E a := by
  intro b hb
  by_cases ne : b = a
  · exact mem_insert.mpr (.inl ne)
  · exact mem_insert.mpr (.inr (mem_neighbors.mpr ⟨ne,e,he,ha,hb⟩))

theorem neighbors_card (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (a : V) :
    (neighbors E a).card = degree E a * 3 := by
  unfold neighbors
  rw [card_biUnion (arm_pair lin a)]
  calc
    _ = ∑ _e ∈ arms E a, 3 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨h,ha⟩ := mem_filter.mp he
      rw [card_erase_of_mem ha,uniform e h]
    _ = _ := by simp [degree, arms]

theorem closed_card (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (a : V) :
    (closed E a).card = degree E a * 3 + 1 := by
  have hn : a ∉ neighbors E a := fun h => (mem_neighbors.mp h).1 rfl
  rw [closed,card_insert_of_notMem hn,neighbors_card uniform lin]

theorem Blocks.ordinary_degree (B : Blocks E H P)
    (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (ha : a ∉ H) : degree E a = 4 := by
  obtain ⟨p,hp,ap⟩ := B.cover a ha
  have cnt := card_sdiff_add_card_inter p H
  rw [B.points p hp,B.directions p hp,← B.incidence p hp a ap ha,closed_card uniform lin] at cnt
  omega

/-- The planes using a direction contribute exactly three lines each. -/
theorem Blocks.direction_degree (B : Blocks E H P)
    (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (hx : x ∈ H) :
    degree E x = (P.filter (x ∈ ·)).card * 3 := by
  let Q := P.filter (x ∈ ·)
  have partition : neighbors E x = Q.biUnion (fun p => p \ H) := by
    ext a
    constructor
    · intro h
      obtain ⟨ne,e,he,xe,ae⟩ := mem_neighbors.mp h
      have ha : a ∉ H := fun ha => ne (card_le_one_iff.mp (B.direction e he).le
        (mem_inter.mpr ⟨ae,ha⟩) (mem_inter.mpr ⟨xe,hx⟩))
      obtain ⟨p,hp,ap⟩ := B.cover a ha
      have xp := subset_closed he ae xe
      rw [B.incidence p hp a ap ha] at xp
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,xp⟩,mem_sdiff.mpr ⟨ap,ha⟩⟩
    · intro h
      obtain ⟨p,hp,ah⟩ := mem_biUnion.mp h
      obtain ⟨ap,ha⟩ := mem_sdiff.mp ah
      obtain ⟨ph,xp⟩ := mem_filter.mp hp
      have ne : a ≠ x := fun eq => ha (eq.symm ▸ hx)
      rw [← B.incidence p ph a ap ha] at xp
      obtain ⟨_,e,he,ae,xe⟩ := mem_neighbors.mp ((mem_insert.mp xp).resolve_left ne.symm)
      exact mem_neighbors.mpr ⟨ne,e,he,xe,ae⟩
  have distinct : (Q : Set (Finset V)).PairwiseDisjoint (fun p => p \ H) := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun a ap aq => ?_
    obtain ⟨pa,ha⟩ := mem_sdiff.mp ap
    exact ne ((B.incidence p (mem_filter.mp hp).1 a pa ha).symm.trans
      (B.incidence q (mem_filter.mp hq).1 a (mem_sdiff.mp aq).1 ha))
  have count : degree E x * 3 = Q.card * 9 := by
    rw [← neighbors_card uniform lin, partition, card_biUnion distinct]
    calc
      _ = ∑ _p ∈ Q, 9 := sum_congr rfl fun p hp => B.points p (mem_filter.mp hp).1
      _ = _ := by simp
  change degree E x = Q.card * 3
  omega

/-- Every pair of extended lines in a plane meets, even parallel lines. -/
theorem Blocks.meet (B : Blocks E H P)
    (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    {p : Finset V} (hp : p ∈ P) (ap : a ∈ p) (ha : a ∉ H) (bp : b ∈ p) (hb : b ∉ H)
    (hf : f ∈ E) (af : a ∈ f) (hg : g ∈ E) (bg : b ∈ g) : ¬ Disjoint f g := by
  intro dis
  have bf : b ∉ f := disjoint_left.mp dis.symm bg
  have fs : f ⊆ neighbors E b := by
    intro x xf
    have xp := subset_closed hf af xf
    rw [B.incidence p hp a ap ha,← B.incidence p hp b bp hb] at xp
    exact (mem_insert.mp xp).resolve_left (fun eq => bf (eq ▸ xf))
  have size := support_card lin hf bf
  rw [inter_eq_left.mpr fs,uniform f hf,← B.ordinary_degree uniform lin hb] at size
  have all := eq_of_subset_of_card_le (filter_subset _ (arms E b)) size.ge
  have h : g ∈ (arms E b).filter (fun i => ¬ Disjoint i f) := by
    rw [all]
    exact mem_filter.mpr ⟨hg,bg⟩
  exact (mem_filter.mp h).2 dis.symm

theorem Blocks.crownFree (B : Blocks E H P)
    (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) : CrownFree E := by
  intro e he f hf g hg h hh _ _ _ fe ge he' fg fh gh
  have noPair {u v : V} {i j : Finset V} (hi : i ∈ E) (hj : j ∈ E)
      (ui : u ∈ i) (ue : u ∈ e) (vj : v ∈ j) (ve : v ∈ e) (dis : Disjoint i j)
      (hu : u ∉ H) (hv : v ∉ H) : False := by
    obtain ⟨p,hp,up⟩ := B.cover u hu
    have vp := subset_closed he ue ve
    rw [B.incidence p hp u up hu] at vp
    exact B.meet uniform lin hp up hu vp hv hi ui hj vj dis
  have unique {u v : V} {i j : Finset V} (ui : u ∈ i) (ue : u ∈ e)
      (vj : v ∈ j) (ve : v ∈ e) (dis : Disjoint i j) (hu : u ∈ H) : v ∉ H := by
    intro hv
    have eq := card_le_one_iff.mp (B.direction e he).le
      (mem_inter.mpr ⟨ue,hu⟩) (mem_inter.mpr ⟨ve,hv⟩)
    exact disjoint_left.mp dis ui (eq.symm ▸ vj)
  obtain ⟨a,af,ae⟩ := not_disjoint_iff.mp fe
  obtain ⟨b,bg,be⟩ := not_disjoint_iff.mp ge
  obtain ⟨c,ch,ce⟩ := not_disjoint_iff.mp he'
  by_cases ha : a ∈ H
  · exact noPair hg hh bg be ch ce gh (unique af ae bg be fg ha) (unique af ae ch ce fh ha)
  by_cases hb : b ∈ H
  · exact noPair hf hh af ae ch ce fh ha (unique bg be ch ce gh hb)
  exact noPair hf hg af ae bg be fg ha hb

theorem Assembly.equality [Fintype V] (A : Assembly E H P)
    (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) :
    3 * E.card = 4 * (Fintype.card V - highCount E 4) := by
  have high : highCount E 4 = H.card := by
    unfold highCount
    congr 1
    ext x
    rw [mem_filter]
    by_cases hx : x ∈ H
    · have h := A.shared x hx
      rw [A.direction_degree uniform lin hx]
      exact iff_of_true ⟨mem_univ _, by omega⟩ hx
    · rw [A.ordinary_degree uniform lin hx]
      simp [hx]
  have count : (∑ a ∈ univ \ H, degree E a) = ∑ e ∈ E, (e \ H).card := by
    simp only [degree,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← card_filter]
    congr 1
    ext x
    simp [and_comm]
  rw [high]
  calc
    _ = ∑ _e ∈ E, 3 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ E, (e \ H).card := by
      apply sum_congr rfl
      intro e he
      have c := card_sdiff_add_card_inter e H
      rw [uniform e he,A.direction e he] at c
      omega
    _ = ∑ a ∈ univ \ H, degree E a := count.symm
    _ = ∑ _a ∈ univ \ H, 4 :=
      sum_congr rfl fun _ ha => A.ordinary_degree uniform lin (mem_sdiff.mp ha).2
    _ = _ := by
      rw [sum_const,card_sdiff_of_subset (subset_univ _),card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

end Petals.Four
