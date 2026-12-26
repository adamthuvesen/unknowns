import uniform.Definitions
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

def arms (E : Finset (Finset V)) (x : V) := E.filter (x ∈ ·)
def away (E : Finset (Finset V)) (x : V) := E.filter (x ∉ ·)
def pts (E : Finset (Finset V)) (x : V) := (arms E x).biUnion (·.erase x)
def suppt (E : Finset (Finset V)) (x : V) (f : Finset V) :=
  (arms E x).filter (fun i => ¬ Disjoint i f)
def Afg (E : Finset (Finset V)) (x : V) (f g : Finset V) :=
  if Disjoint f g then (suppt E x f ∩ suppt E x g).card else 0
def A (E : Finset (Finset V)) (x : V) :=
  ∑ f ∈ away E x, ∑ g ∈ away E x, Afg E x f g

theorem arm_size (unif : ∀ i ∈ E, i.card = q+1) (hi : i ∈ arms E x) :
    (i.erase x).card = q := by
  obtain ⟨he,hx⟩ := mem_filter.mp hi
  rw [card_erase_of_mem hx, unif _ he, Nat.add_sub_cancel]

theorem groups_disj (lin : Linear E) (x : V) :
    (↑(arms E x) : Set (Finset V)).PairwiseDisjoint (·.erase x) := by
  intro i hi j hj ne
  obtain ⟨ie,xi⟩ := mem_filter.mp hi
  obtain ⟨je,xj⟩ := mem_filter.mp hj
  apply disjoint_left.mpr
  intro y yi yj
  exact lin.excludes ie je ne.symm xi (mem_of_mem_erase yi) xj
    (mem_erase.mp yi).1.symm (mem_of_mem_erase yj)

theorem pts_card (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (x : V) :
    (pts E x).card = degree E x * q := by
  rw [pts, card_biUnion (groups_disj lin x)]
  calc
    _ = ∑ _ ∈ arms E x, q := sum_congr rfl fun _ hi => arm_size unif hi
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; rfl

theorem no_same (hi : i ∈ arms E x) (hf : f ∈ away E x) : f ≠ i :=
  fun eq => (mem_filter.mp hf).2 (eq.symm ▸ (mem_filter.mp hi).2)

theorem degree_minus (lin : Linear E) (hi : i ∈ arms E x) (hy : y ∈ i.erase x) :
    degree (away E x) y + 1 = degree E y := by
  obtain ⟨ie,xi⟩ := mem_filter.mp hi
  obtain ⟨yx,yi⟩ := mem_erase.mp hy
  have eq : (away E x).filter (y ∈ ·) = (E.filter (y ∈ ·)).erase i := by
    ext f
    simp only [away,mem_filter,mem_erase]
    constructor
    · exact fun ⟨⟨fe,xf⟩,yf⟩ => ⟨fun h => xf (h.symm ▸ xi),fe,yf⟩
    · exact fun ⟨ne,fe,yf⟩ => ⟨⟨fe,lin.excludes ie fe ne yi xi yf yx⟩,yf⟩
  unfold degree
  rw [eq,card_erase_add_one (mem_filter.mpr ⟨ie,yi⟩)]

theorem group_hit (lin : Linear E) (hi : i ∈ arms E x) (hf : f ∈ away E x) :
    (i.erase x ∩ f).card = if ¬ Disjoint i f then 1 else 0 := by
  split
  next hit =>
    obtain ⟨y,yi,yf⟩ := not_disjoint_iff.mp hit
    have le := (card_le_card (inter_subset_inter (erase_subset x i) (Subset.refl f))).trans
      (lin i (mem_filter.mp hi).1 f (mem_filter.mp hf).1 (no_same hi hf).symm)
    exact le.antisymm (one_le_card.mpr ⟨y,mem_inter.mpr ⟨mem_erase.mpr
      ⟨fun h => (mem_filter.mp hf).2 (h ▸ yf),yi⟩,yf⟩⟩)
  next miss =>
    have d := (not_not.mp miss).mono_left (erase_subset x i)
    simp [disjoint_iff_inter_eq_empty.mp d]

theorem k_eq (lin : Linear E) (hf : f ∈ away E x) :
    k (pts E x) f = (suppt E x f).card := by
  calc
    _ = ∑ y ∈ pts E x, if y ∈ f then 1 else 0 := by
      rw [sum_ite_mem,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]; rfl
    _ = ∑ i ∈ arms E x, if ¬ Disjoint i f then 1 else 0 := by
      rw [pts,sum_biUnion (groups_disj lin x)]
      apply sum_congr rfl
      intro i hi
      rw [sum_ite_mem,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,group_hit lin hi hf]
    _ = _ := by rw [sum_boole,Nat.cast_id]; rfl

theorem k_le (unif : ∀ i ∈ E, i.card = q+1) (hf : f ∈ away E x) :
    k (pts E x) f ≤ q+1 :=
  (card_le_card inter_subset_right).trans (unif _ (mem_filter.mp hf).1).le

theorem sum_deg (Y : Finset V) (F : Finset (Finset V)) :
    ∑ y ∈ Y, degree F y = T Y F := by
  unfold degree T k
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun f _ => by rw [← card_filter, filter_mem_eq_inter]

theorem cover (free : CrownFree E) (hf : f ∈ away E x) (hg : g ∈ away E x)
    (pos : 0 < Afg E x f g) : suppt E x f ∪ suppt E x g = arms E x := by
  unfold Afg at pos
  split at pos
  next fg =>
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨if',ig⟩ := mem_inter.mp hi
    obtain ⟨ii,if'⟩ := mem_filter.mp if'
    have ig' := (mem_filter.mp ig).2
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro j hj
    by_contra miss
    have jf : Disjoint j f :=
      by_contra fun h => miss (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,h⟩)))
    have jg : Disjoint j g :=
      by_contra fun h => miss (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,h⟩)))
    obtain ⟨je,xj⟩ := mem_filter.mp hj
    exact free i (mem_filter.mp ii).1 f (mem_filter.mp hf).1 g (mem_filter.mp hg).1
      j je (no_same ii hf) (no_same ii hg) (fun e => if' (e ▸ jf))
      (fun d => if' d.symm) (fun d => ig' d.symm)
      (not_disjoint_iff.mpr ⟨x,xj,(mem_filter.mp ii).2⟩) fg jf.symm jg.symm
  next => omega

theorem pair_eq (lin : Linear E) (free : CrownFree E)
    (hf : f ∈ away E x) (hg : g ∈ away E x) (pos : 0 < Afg E x f g) :
    Afg E x f g + degree E x = k (pts E x) f + k (pts E x) g := by
  have c := card_union_add_card_inter (suppt E x f) (suppt E x g)
  rw [cover free hf hg pos] at c
  rw [k_eq lin hf,k_eq lin hg]
  unfold Afg at *
  split at pos
  next d => rw [ite_eq_left d,add_comm]; exact c
  next => omega

end Uniform
