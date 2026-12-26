import four.Table
import four.Support

namespace Petals.Four
open Finset

private theorem floor_cap (a b c d : ℕ) :
    floorCost a (cap b) (cap c) (cap d) = floorCost a b c d := by
  by_cases h : 8 ≤ b ∨ 8 ≤ c ∨ 8 ≤ d
  · have hc : 8 ≤ cap b ∨ 8 ≤ cap c ∨ 8 ≤ cap d := by unfold cap; omega
    rw [floorCost, ite_eq_left hc, floorCost, ite_eq_left h]
  · have hb : cap b = b := by unfold cap; omega
    have hc : cap c = c := by unfold cap; omega
    have hd : cap d = d := by unfold cap; omega
    rw [hb,hc,hd]

private theorem net_cap (a b c d : ℕ) :
    net (cap a) (cap b) (cap c) (cap d) = net a b c d := by
  by_cases h : 8 ≤ a
  · have hc : cap a = 8 := by unfold cap; omega
    have ne : ¬ (a = 6 ∨ a = 7) := by omega
    simp [hc,net,pay,ne,not_lt.mpr h]
  · have hc : cap a = a := by unfold cap; omega
    simp only [hc, net, floor_cap]

private def index (n : ℕ) : Fin 8 := ⟨cap n - 1, by unfold cap; omega⟩

private theorem index_val {n : ℕ} (h : 0 < n) : (index n).val + 1 = cap n := by
  simp only [index,cap]
  omega

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {e : Finset V}

private theorem corner
    (low : ∀ x y z w : V, e = {x,y,z,w} → (degree E x = 6 ∨ degree E x = 7) →
      floorCost (degree E x) (degree E y) (degree E z) (degree E w) ≤ cost E x y)
    {x y z w : V} (eq : e = {x,y,z,w})
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    net (degree E x) (degree E y) (degree E z) (degree E w) ≤
      pay (degree E x) + transfer E x e := by
  unfold net transfer
  split
  · next hx =>
      have Y := low x y z w eq hx
      have Z := low x z y w (by rw [eq,insert_comm y z]) hx
      have W := low x w y z (by rw [eq,insert_comm w y,pair_comm w z]) hx
      have nx : x ∉ ({y,z,w} : Finset V) := by simp [xy,xz,xw]
      have ny : y ∉ ({z,w} : Finset V) := by simp [yz,yw]
      have nz : z ∉ ({w} : Finset V) := by simp [zw]
      rw [eq,erase_insert nx,sum_insert ny,sum_insert nz,sum_singleton]
      omega
  · exact le_rfl

def standardEdge (E : Finset (Finset V)) (e : Finset V) : Prop :=
  (∀ v ∈ e, degree E v = 4 ∨ 8 ≤ degree E v) ∧
  (e.filter (fun v => 8 ≤ degree E v)).card = 1

private theorem from_profile {x y z w : V} (eq : e = {x,y,z,w})
    (h : profile (cap (degree E x)) (cap (degree E y))
      (cap (degree E z)) (cap (degree E w))) : standardEdge E e := by
  unfold profile cap at h
  constructor
  · intro v hv
    simp only [eq,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · have threshold (v : V) : 8 ≤ degree E v ↔ min (degree E v) 8 = 8 := by omega
    rw [eq]
    simp only [filter_insert, filter_singleton, threshold]
    rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;> simp [a,b,c,d]

theorem edge_bound (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (free : CrownFree E) {e : Finset V} (he : e ∈ E)
    (low : ∀ x y z w : V, e = {x,y,z,w} → (degree E x = 6 ∨ degree E x = 7) →
      floorCost (degree E x) (degree E y) (degree E z) (degree E w) ≤ cost E x y) :
    (1575 : ℤ) ≤ ∑ x ∈ e, (pay (degree E x) + transfer E x e) ∧
    ((∑ x ∈ e, (pay (degree E x) + transfer E x e)) ≤ 1575 → standardEdge E e) := by
  obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,eq⟩ := card_eq_four.mp (uniform e he)
  have hx : x ∈ e := by simp [eq]
  have hy : y ∈ e := by simp [eq]
  have hz : z ∈ e := by simp [eq]
  have hw : w ∈ e := by simp [eq]
  have pos (v : V) (hv : v ∈ e) : 0 < degree E v := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩⟩
  have admissible : legal (cap (degree E x)) (cap (degree E y))
      (cap (degree E z)) (cap (degree E w)) := by
    unfold legal cap
    intro dx dy dz dw
    have leafless : ∀ v ∈ e, 2 ≤ degree E v := by
      intro v hv
      simp only [eq,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have bound {u v : V} (hu : u ∈ e) (hv : v ∈ e) (ne : u ≠ v)
        (du : min (degree E u) 8 = 8) : min (degree E v) 8 ≤ 4 :=
      (min_le_left _ _).trans (low_neighbors (by decide) uniform lin free he
        leafless hu (by omega) hv ne.symm)
    exact ⟨fun h => ⟨bound hx hy xy h,bound hx hz xz h,bound hx hw xw h⟩,
      fun h => ⟨bound hy hx xy.symm h,bound hy hz yz h,bound hy hw yw h⟩,
      fun h => ⟨bound hz hx xz.symm h,bound hz hy yz.symm h,bound hz hw zw h⟩,
      fun h => ⟨bound hw hx xw.symm h,bound hw hy yw.symm h,bound hw hz zw.symm h⟩⟩
  have table := checkNet (index (degree E x)) (index (degree E y))
    (index (degree E z)) (index (degree E w))
  simp only [index_val (pos x hx),index_val (pos y hy),index_val (pos z hz),
    index_val (pos w hw),totalNet,net_cap] at table
  have X := corner low eq xy xz xw yz yw zw
  have Y := corner low (by rw [eq,insert_comm x y]) xy.symm yz yw xz xw zw
  have Z := corner low (by rw [eq,insert_comm z x,insert_comm z y]) xz.symm yz.symm zw xy xw yw
  have W := corner low (by rw [eq,insert_comm w x,insert_comm w y,pair_comm w z])
    xw.symm yw.symm zw.symm xy xz yz
  have nx : x ∉ ({y,z,w} : Finset V) := by simp [xy,xz,xw]
  have ny : y ∉ ({z,w} : Finset V) := by simp [yz,yw]
  have nz : z ∉ ({w} : Finset V) := by simp [zw]
  obtain ⟨bound, strict⟩ := table admissible
  have total := add_le_add (add_le_add (add_le_add X Y) Z) W
  rw [← show ∑ v ∈ ({x,y,z,w} : Finset V), (pay (degree E v) + transfer E v e) =
      ∑ v ∈ e, (pay (degree E v) + transfer E v e) by rw [← eq],
    sum_insert nx,sum_insert ny,sum_insert nz,sum_singleton,← add_assoc,← add_assoc]
  exact ⟨bound.trans total, fun h => from_profile eq (strict (total.trans h))⟩

end Petals.Four

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- For each vertex, the total transfer across its edges is nonpositive. -/
private theorem balanced (lin : Linear E) (x : V)
    (upper : (degree E x = 6 ∨ degree E x = 7) →
      (∑ y ∈ neighbors E x, cost E x y) ≤ (degree E x : ℤ) * quota (degree E x)) :
    ∑ e ∈ arms E x, transfer E x e ≤ 0 := by
  by_cases dx : degree E x = 6 ∨ degree E x = 7
  · have total := upper dx
    unfold neighbors at total
    rw [sum_biUnion (arm_pair lin x)] at total
    simp only [transfer,ite_eq_left dx]
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change 3 * (_ - (degree E x : ℤ) * quota (degree E x)) ≤ 0
    omega
  · simp [transfer,dx]

private theorem budget_point (d : ℕ) :
    (d : ℤ) * pay d ≤ if 8 ≤ d then 0 else 2100 := by
  by_cases h : d < 8
  · rw [pay,ite_eq_left h,ite_eq_right (not_le.mpr h)]
    exact_mod_cast Nat.mul_div_le 2100 d
  · simp [pay,h,not_lt.mp h]

private theorem regroup [Fintype V] (w : V → Finset V → ℤ) :
    (∑ e ∈ E, ∑ x ∈ e, w x e) = ∑ x, ∑ e ∈ arms E x, w x e := by
  simp only [arms,sum_filter]
  rw [sum_comm (s := univ)]
  simp only [sum_ite_mem,univ_inter]

theorem finish {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (upper : ∀ x, (degree E x = 6 ∨ degree E x = 7) →
      (∑ y ∈ neighbors E x, cost E x y) ≤ (degree E x : ℤ)*quota (degree E x))
    (low : ∀ e ∈ E, ∀ x y z w : V, e = {x,y,z,w} → (degree E x = 6 ∨ degree E x = 7) →
      floorCost (degree E x) (degree E y) (degree E z) (degree E w) ≤ cost E x y) :
    3*E.card ≤ 4*(Fintype.card V - highCount E 4) ∧
    (3*E.card = 4*(Fintype.card V - highCount E 4) →
      (∀ x, 0 < degree E x) ∧ ∀ e ∈ E, standardEdge E e) := by
  let w (x : V) (e : Finset V) := pay (degree E x) + transfer E x e
  let budget (x : V) : ℤ := if 8 ≤ degree E x then 0 else 2100
  have edges (e) (he : e ∈ E) : (1575 : ℤ) ≤ ∑ x ∈ e, w x e :=
    (edge_bound uniform lin free he (low e he)).1
  have points (x) (_ : x ∈ (univ : Finset V)) : ∑ e ∈ arms E x, w x e ≤ budget x := by
    unfold w
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact (add_le_of_nonpos_right (balanced lin x (upper x))).trans (budget_point _)
  have left := sum_le_sum edges
  have right := sum_le_sum points
  have mid := regroup (E := E) w
  have total := left.trans (mid.le.trans right)
  have counts : (∑ _e ∈ E, (1575 : ℤ)) = 1575 * (E.card : ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have budgetSum : ∑ x, budget x = 2100 * ((Fintype.card V - highCount E 4 : ℕ) : ℤ) := by
    unfold budget
    rw [sum_ite,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,mul_comm]
    congr 2
    have partition := card_filter_add_card_filter_not (s := univ) (fun x => 8 ≤ degree E x)
    rw [card_univ] at partition
    unfold highCount
    norm_num at partition ⊢
    omega
  constructor
  · omega
  intro sharp
  have pts := (sum_eq_sum_iff_of_le points).mp (by omega)
  have es := (sum_eq_sum_iff_of_le edges).mp (by omega)
  constructor
  · intro x
    by_contra! h
    have zero := Nat.eq_zero_of_le_zero h
    have empty : arms E x = ∅ := card_eq_zero.mp zero
    have spent := pts x (mem_univ _)
    simp [empty,budget,zero] at spent
  · exact fun e he => (edge_bound uniform lin free he (low e he)).2 (es e he).ge

end Petals.Four
