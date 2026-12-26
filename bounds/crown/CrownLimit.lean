import crown.Lower
import crown.ProfileTotal
import crown.Scale
import crown.Combine
import crown.Locality
import crown.EraseStart

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V] {U : Finset V} {D : Finset (Finset V)}
    {O : Finset V → Finset V} {H : Finset V}
    {r ε τ δ η c ρ : ℝ} {K B : ℕ}

set_option maxHeartbeats 1500000

theorem upper_partition (sys : Erasure D O H)
    (hr : 0 < r) (ht : 0 < τ) (hd : 0 < δ) (he : 0 < η) (big : 4 ≤ τ*r)
    (hc : 0 < c) (enough : 1+4/(δ*η) ≤ (K : ℝ)) (cover : 2 < (B : ℝ)*ρ)
    (width : ∀ f ∈ D, (f.card : ℝ) ≤ r)
    (cap : ∀ x, (degree D x : ℝ) ≤ 2*r)
    {C : Finset (Finset (Finset V))} {R : Finset (Finset V)}
    (part : ClusterPartition Erasure.adjacent D D C R r ε)
    (param : 2*δ*r^2 + 2*r < (1-2*ε)*(c*r^2)) (nn : 0 ≤ 1-2*ε)
    (ce : c = ε^2/2) :
    ∃ b : ℝ, b ≤ C.card * exceptionalCost r τ δ η ∧
      ∑ x ∈ U, ∑ A ∈ C, (degree A x : ℝ)^2 / A.card ≤
        U.card + 2*r*C.card*2^(K*B) + 2*ρ^2*U.card/(τ*c) + 4/c*b + τ/c*D.card := by
  classical
  have incl : C.biUnion id ⊆ D := fun _ h => part.2.2.1 ▸ mem_union_left R h
  have large (A) (ha : A ∈ C) : c*r^2 ≤ (A.card : ℝ) := by
    rw [ce]
    exact (part.2.2.2.1 A ha).2.1
  have get (A) (ha : A ∈ C) :=
    local_lists (U := U) sys hr ht hd he big enough part.1 incl ha cap
      (part.2.2.2.1 A ha).2.2.1 width (by
        intro e h
        have sub : A.filter (Erasure.adjacent e) ⊆ touches A e :=
          fun _ g => mem_filter.mpr ⟨(mem_filter.mp g).1,(mem_filter.mp g).2.2⟩
        exact param.trans_le ((mul_le_mul_of_nonneg_left (large A ha) nn).trans
          (((part.2.2.2.1 A ha).2.2.2 e h).trans (Nat.cast_le.mpr (card_le_card sub)))))
  choose! bad near ok using get
  let X := C.biUnion bad
  have loc : ∀ x ∈ U, x ∉ X → ∀ A ∈ C, ∀ B' ∈ C,
      τ*r ≤ (degree A x : ℝ) → τ*r ≤ (degree B' x : ℝ) → B' ∈ near A :=
    fun x hx clean A ha B' hb da db =>
      (ok A ha).2.2 x hx (fun h => clean (mem_biUnion.mpr ⟨A,ha,h⟩)) da B' hb db
  refine ⟨X.card,?_,?_⟩
  · have u : (X.card : ℝ) ≤ ∑ A ∈ C, ((bad A).card : ℝ) := by
      unfold X
      exact_mod_cast card_biUnion_le
    rw [← nsmul_eq_mul]
    exact u.trans (sum_le_card_nsmul _ _ _ (fun A ha => (ok A ha).1))
  · have total := degree_profile_total (A := id) (near := near) hr ht hc cover part.1
      (sys.restrict incl).reduced_linear
      (fun x _ => (Nat.cast_le.mpr (deg_mono incl x)).trans (cap x))
      (fun e h => width e (incl h)) large loc (fun A ha => (ok A ha).2.1)
    rw [← mul_assoc (2*r)] at total
    exact total.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card incl)) (by positivity)) _)

end Petals
