import Std

/-! Internal vertices of good three-edge paths with fixed ordered ends.
    A direct reduction from the graph exclusions. Entropy estimates are separate. -/

namespace Hexagon

variable {V : Type}

structure Inside (V : Type) where
  first : V
  last : V

/-- Two different good paths share a position. The other position
    gives the two centres, heavy partners with a common neighbour. -/
def Meet (heavy arrow : V → V → Prop) (u v : V) (p q : Inside V) : Prop :=
  (p.first = q.first ∧ p.last ≠ q.last ∧ heavy p.last q.last ∧
    arrow p.last p.first ∧ arrow p.last v) ∨
  (p.last = q.last ∧ p.first ≠ q.first ∧ heavy p.first q.first ∧
    arrow p.first u ∧ arrow p.first p.last)

def Outward (arrow : V → V → Prop) (u v : V) (p : Inside V) : Prop :=
  (arrow p.first u ∧ arrow p.first p.last) ∨ (arrow p.last p.first ∧ arrow p.last v)

variable {heavy arrow adj : V → V → Prop} {u v : V}

/-- For each fixed centre, its heavy partners have disjoint common
    neighbour sets with it. -/
def DisjointPartners (heavy adj : V → V → Prop) : Prop :=
  ∀ ⦃x y z a⦄, heavy x y → heavy x z → adj x a → adj y a → adj z a → y = z

def Heavy (adj : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ∃ s : List V, s.Nodup ∧ 5 ≤ s.length ∧ ∀ a ∈ s, adj x a ∧ adj y a

def NoSix (adj : V → V → Prop) : Prop :=
  ∀ ⦃a b c d e f⦄, [a,b,c,d,e,f].Nodup →
    adj a b → adj b c → adj c d → adj d e → adj e f → adj f a → False

private theorem fresh {x y : V} (h : Heavy adj x y) (t : List V) (short : t.length < 5) :
    ∃ b, b ∉ t ∧ adj x b ∧ adj y b := by
  obtain ⟨_, s, nd, len, valid⟩ := h
  by_cases sub : s ⊆ t
  · have := nd.length_le_of_subset sub
    omega
  · exact Classical.byContradiction fun none => sub fun {b} hb =>
      Classical.byContradiction fun out => none ⟨b, out, valid b hb⟩

theorem heavyDisjoint (sym : ∀ {a b}, adj a b → adj b a)
    (irr : ∀ a, ¬ adj a a) (free : NoSix adj) : DisjointPartners (Heavy adj) adj := by
  intro x y z u hy hz xu yu zu
  apply Classical.byContradiction
  intro yz
  have ne : ∀ {a b}, adj a b → a ≠ b := by
    rintro a b h rfl
    exact irr _ h
  obtain ⟨a, ha, xa, ya⟩ := fresh hy [z,u] (by simp)
  obtain ⟨b, hb, xb, zb⟩ := fresh hz [y,u,a] (by simp)
  apply free (a := x) (b := a) (c := y) (d := u) (e := z) (f := b) _ xa (sym ya) yu (sym zu) zb (sym xb)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
  exact ⟨⟨ne xa, hy.1, ne xu, hz.1, ne xb⟩, ⟨(ne ya).symm, ha.2, ha.1, Ne.symm hb.2.2⟩,
    ⟨ne yu, yz, Ne.symm hb.1⟩, ⟨(ne zu).symm, Ne.symm hb.2.1⟩, ne zb, by simp⟩

#print axioms heavyDisjoint

/-- An edge receives a request from a heavy pair at its first endpoint. -/
def Request (adj : V → V → Prop) (x u : V) : Prop :=
  adj x u ∧ ∃ y, Heavy adj x y ∧ adj y u

def Marked (adj : V → V → Prop) (x u : V) : Prop :=
  Request adj x u ∧ Request adj u x

/-- Only unopposed requests constrain the choice of direction. -/
def Respects (adj arrow : V → V → Prop) : Prop :=
  ∀ ⦃x u⦄, Request adj x u → ¬ Marked adj x u → arrow x u

structure GraphLaws (adj : V → V → Prop) : Prop where
  sym : ∀ {a b}, adj a b → adj b a
  irr : ∀ a, ¬ adj a a
  free : NoSix adj

namespace GraphLaws

variable (g : GraphLaws adj)
include g

theorem ne {a b : V} (h : adj a b) : a ≠ b := by
  rintro rfl
  exact g.irr _ h

theorem conflictPartner {x y z : V}
    (hy : Heavy adj x y) (hz : Heavy adj u z)
    (xu : adj x u) (yu : adj y u) (zx : adj z x) : y = z := by
  apply Classical.byContradiction
  intro yz
  obtain ⟨a, ha, xa, ya⟩ := fresh hy [u,z] (by simp)
  obtain ⟨b, hb, ub, zb⟩ := fresh hz [x,y,a] (by simp)
  apply g.free (a := x) (b := a) (c := y) (d := u) (e := b) (f := z)
    _ xa (g.sym ya) yu ub (g.sym zb) zx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
  exact ⟨⟨g.ne xa, hy.1, g.ne xu, Ne.symm hb.1, (g.ne zx).symm⟩,
    ⟨(g.ne ya).symm, ha.1, Ne.symm hb.2.2, ha.2⟩, ⟨g.ne yu, Ne.symm hb.2.1, yz⟩,
    ⟨g.ne ub, hz.1⟩, (g.ne zb).symm, by simp⟩

private theorem markPartner {x y : V} (h : Heavy adj x y)
    (yu : adj y u) (m : Marked adj x u) : Heavy adj y u ∧ adj y x := by
  obtain ⟨z, hz, zx⟩ := m.2.2
  obtain rfl := g.conflictPartner h hz m.1.1 yu zx
  obtain ⟨hne, s, nd, len, ok⟩ := hz
  exact ⟨⟨hne.symm, s, nd, len, fun a ha => (ok a ha).symm⟩, zx⟩

theorem markUnique {x y : V} (h : Heavy adj x y)
    (yu : adj y u) (yv : adj y v) (mu : Marked adj x u) (mv : Marked adj x v) :
    u = v := by
  obtain ⟨hu, yx⟩ := g.markPartner h yu mu
  exact heavyDisjoint (adj := adj) g.sym g.irr g.free hu (g.markPartner h yv mv).1 yx mu.2.1 mv.2.1

end GraphLaws

#print axioms GraphLaws.conflictPartner
#print axioms GraphLaws.markUnique

/-- A non-reversing two-step walk on a four-cycle with two light diagonals. -/
def LightSquare (adj : V → V → Prop) (u x v : V) : Prop :=
  ¬ Heavy adj u v ∧ ∃ y, x ≠ y ∧ adj y u ∧ adj y v ∧ ¬ Heavy adj x y

def MarkException (adj : V → V → Prop) (u x v : V) : Prop :=
  ∃ y, Heavy adj x y ∧ adj y u ∧ adj y v ∧ (Marked adj x u ∨ Marked adj x v)

structure Survives (adj : V → V → Prop) (u x v : V) : Prop where
  left : adj x u
  right : adj x v
  distinct : u ≠ v
  noTriangle : ¬ adj u v
  light : ¬ Heavy adj u v
  noSquare : ¬ LightSquare adj u x v
  unmarked : ¬ MarkException adj u x v

structure Good (adj : V → V → Prop) (u v : V) (p : Inside V) : Prop where
  simple : [u,p.first,p.last,v].Nodup
  start : Survives adj u p.first p.last
  finish : Survives adj p.first p.last v

private theorem centres {x y : V} (respect : Respects adj arrow)
    (p : Survives adj u x v) (q : Survives adj u y v) (xy : x ≠ y) :
    Heavy adj x y ∧ arrow x u ∧ arrow x v := by
  have h : Heavy adj x y := Classical.byContradiction fun light =>
    p.noSquare ⟨p.light, y, xy, q.left, q.right, light⟩
  exact ⟨h, respect ⟨p.left, y, h, q.left⟩ fun m =>
    p.unmarked ⟨y, h, q.left, q.right, .inl m⟩,
    respect ⟨p.right, y, h, q.right⟩ fun m =>
    p.unmarked ⟨y, h, q.left, q.right, .inr m⟩⟩

private theorem intersectPaths {a b c d : V} (free : NoSix adj)
    (p : [u,a,b,v].Nodup) (q : [u,c,d,v].Nodup)
    (ua : adj u a) (ab : adj a b) (bv : adj b v)
    (vd : adj v d) (dc : adj d c) (cu : adj c u) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  apply Classical.byContradiction
  simp only [not_or]
  rintro ⟨ac, ad, bc, bd⟩
  apply free (a := u) (b := a) (c := b) (d := v) (e := d) (f := c) _ ua ab bv vd dc cu
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at p q ⊢
  exact ⟨⟨p.1.1, p.1.2.1, p.1.2.2, q.1.2.1, q.1.1⟩,
    ⟨p.2.1.1, p.2.1.2, ad, ac⟩, ⟨p.2.2.1, bd, bc⟩,
    ⟨Ne.symm q.2.2.1, Ne.symm q.2.1.2⟩, Ne.symm q.2.1.1, by simp⟩

theorem goodMeet (g : GraphLaws adj) (respect : Respects adj arrow)
    {p q : Inside V} (hp : Good adj u v p) (hq : Good adj u v q) (ne : p ≠ q) :
    Meet (Heavy adj) arrow u v p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have hits := intersectPaths g.free hp.simple hq.simple
    (g.sym hp.start.left) hp.start.right hp.finish.right
    (g.sym hq.finish.right) hq.finish.left hq.start.left
  change a = c ∨ a = d ∨ b = c ∨ b = d at hits
  rcases hits with rfl | rfl | rfl | rfl
  · have h : b ≠ d := by rintro rfl; exact ne rfl
    exact .inl ⟨rfl, h, centres respect hp.finish hq.finish h⟩
  · exact False.elim (hp.finish.noTriangle hq.finish.right)
  · exact False.elim (hp.start.noTriangle (g.sym hq.start.left))
  · have h : a ≠ c := by rintro rfl; exact ne rfl
    exact .inr ⟨rfl, h, centres respect hp.start hq.start h⟩

#print axioms goodMeet

theorem multiplicity (paths : List (Inside V)) (nd : paths.Nodup)
    (disj : DisjointPartners heavy adj)
    (ends : ∀ p ∈ paths, adj p.first u ∧ adj p.last v)
    (meet : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Meet heavy arrow u v p q) :
    paths.length ≤ 2 ∧
    (∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Outward arrow u v p) := by
  constructor
  · match paths with
    | [] | [_] | [_, _] => simp
    | p :: q :: r :: tail =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      have ep := ends p (by simp)
      have eq := ends q (by simp)
      have er := ends r (by simp)
      have pq := meet p (by simp) q (by simp) nd.1.1
      have pr := meet p (by simp) r (by simp) nd.1.2.1
      have qr := meet q (by simp) r (by simp) nd.2.1.1
      exfalso
      rcases pq with ⟨pq1, pq2, h, _⟩ | ⟨pq2, pq1, h, _⟩ <;>
        rcases pr with ⟨pr1, pr2, k, _⟩ | ⟨pr2, pr1, k, _⟩
      · exact nd.2.1.1 (by
          have a := pq1.symm.trans pr1
          have b := disj h k ep.2 eq.2 er.2
          cases q; cases r; simp_all)
      · exact qr.elim (fun t => pr1 (pq1.trans t.1)) (fun t => pq2 (pr2.trans t.1.symm))
      · exact qr.elim (fun t => pq1 (pr1.trans t.1.symm)) (fun t => pr2 (pq2.trans t.1))
      · exact nd.2.1.1 (by
          have a := disj h k ep.1 eq.1 er.1
          have b := pq2.symm.trans pr2
          cases q; cases r; simp_all)
  · intro p hp q hq h
    exact (meet p hp q hq h).elim (fun t => .inr t.2.2.2) (fun t => .inl t.2.2.2)

#print axioms multiplicity

theorem goodMultiplicity (g : GraphLaws adj) (respect : Respects adj arrow)
    (paths : List (Inside V)) (nd : paths.Nodup)
    (ok : ∀ p ∈ paths, Good adj u v p) :
    paths.length ≤ 2 ∧
    (∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Outward arrow u v p) :=
  multiplicity paths nd (heavyDisjoint (adj := adj) g.sym g.irr g.free)
    (fun p hp => ⟨(ok p hp).start.left, (ok p hp).finish.right⟩)
    (fun p hp q hq => goodMeet g respect (ok p hp) (ok q hq))

#print axioms goodMultiplicity

/-! Counting ordered endpoint pairs through a fixed centre. -/

def Bounded (P : Inside V → Prop) (n : Nat) : Prop :=
  ∀ ps : List (Inside V), ps.Nodup → (∀ p ∈ ps, P p) → ps.length ≤ n

namespace Bounded

variable {P Q : Inside V → Prop} {n m : Nat}

theorem mono (h : Bounded P n) (sub : ∀ p, Q p → P p) : Bounded Q n :=
  fun ps nd ok => h ps nd fun p hp => sub p (ok p hp)

theorem union (h : Bounded P n) (k : Bounded Q m) :
    Bounded (fun p => P p ∨ Q p) (n + m) := by
  classical
  intro ps nd ok
  let f := fun p => decide (P p)
  have left := h (ps.filter f) (nd.sublist List.filter_sublist) fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have right := k (ps.filter fun p => !f p) (nd.sublist List.filter_sublist) fun p hp => by
    obtain ⟨mem, neg⟩ := List.mem_filter.mp hp
    exact (ok p mem).resolve_left (by simpa [f] using neg)
  have split : ∀ l : List (Inside V),
      (l.filter f).length + (l.filter fun p => !f p).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      cases e : f p <;> simp [e] <;> omega
  have := split ps
  omega

theorem single (unique : ∀ p q, P p → P q → p = q) : Bounded P 1 := by
  intro ps nd ok
  match ps with
  | [] | [_] => simp
  | p :: q :: tail =>
    have eq := unique p q (ok p (by simp)) (ok q (by simp))
    exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

theorem rows (f : Inside V → V) (s : List V) (mem : ∀ p, P p → f p ∈ s)
    (bound : ∀ a, Bounded (fun p => P p ∧ f p = a) n) :
    Bounded P (n * s.length) := by
  suffices h : ∀ t : List V, Bounded (fun p => P p ∧ f p ∈ t) (n * t.length) from
    (h s).mono fun p hp => ⟨hp, mem p hp⟩
  intro t
  induction t with
  | nil =>
    intro ps _ ok
    cases ps with
    | nil => simp
    | cons p tail => exact False.elim (List.not_mem_nil (ok p (by simp)).2)
  | cons a t ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply ((bound a).union ih).mono
    rintro p ⟨hp, mem⟩
    exact (List.mem_cons.mp mem).imp (fun e => ⟨hp, e⟩) (fun e => ⟨hp, e⟩)

theorem injection (f : Inside V → V) (s : List V) (mem : ∀ p, P p → f p ∈ s)
    (inj : ∀ p q, P p → P q → f p = f q → p = q) : Bounded P s.length := by
  simpa only [Nat.one_mul] using rows (n := 1) f s mem fun _ =>
    single fun p q hp hq => inj p q hp.1 hq.1 (hp.2.trans hq.2.symm)

end Bounded

private theorem insideEq {p q : Inside V} (a : p.first = q.first) (b : p.last = q.last) :
    p = q := by
  cases p; cases q; simp_all

structure Wedge (adj : V → V → Prop) (x : V) (p : Inside V) : Prop where
  left : adj x p.first
  right : adj x p.last

namespace GraphLaws

variable (g : GraphLaws adj) (x : V) (s : List V) (allN : ∀ a, adj x a → a ∈ s)
include g allN

theorem heavyCount :
    Bounded (fun p => Wedge adj x p ∧ Heavy adj p.first p.last) s.length := by
  apply Bounded.injection Inside.first s (fun p hp => allN _ hp.1.left)
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨p,h⟩ ⟨q,k⟩ (e : a = c)
  subst c
  exact insideEq rfl (heavyDisjoint (adj := adj) g.sym g.irr g.free h k
    (g.sym p.left) (g.sym p.right) (g.sym q.right))

omit allN in
private theorem sameMarked {a b c : V}
    (xa : adj x a) (mb : Marked adj x b) (mc : Marked adj x c)
    (hb : ∃ y, Heavy adj x y ∧ adj y a ∧ adj y b)
    (hc : ∃ z, Heavy adj x z ∧ adj z a ∧ adj z c) : b = c := by
  obtain ⟨y,hy,ya,yb⟩ := hb
  obtain ⟨z,hz,za,zc⟩ := hc
  obtain rfl := heavyDisjoint (adj := adj) g.sym g.irr g.free hy hz xa ya za
  exact g.markUnique hy yb zc mb mc

theorem markedCount :
    Bounded (fun p => Wedge adj x p ∧ MarkException adj p.first x p.last)
      (2 * s.length) := by
  let P := fun p : Inside V => Wedge adj x p ∧
    ∃ y, Heavy adj x y ∧ adj y p.first ∧ adj y p.last
  have l : Bounded (fun p => P p ∧ Marked adj x p.first) s.length := by
    apply Bounded.injection Inside.last s (fun p hp => allN _ hp.1.1.right)
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨⟨p,y,hy,ya,yb⟩,ma⟩ ⟨⟨_,z,hz,zc,zd⟩,mc⟩ (e : b = d)
    subst d
    exact insideEq (g.sameMarked x p.right ma mc ⟨y,hy,yb,ya⟩ ⟨z,hz,zd,zc⟩) rfl
  have r : Bounded (fun p => P p ∧ Marked adj x p.last) s.length := by
    apply Bounded.injection Inside.first s (fun p hp => allN _ hp.1.1.left)
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨⟨p,h⟩,mb⟩ ⟨⟨_,k⟩,md⟩ (e : a = c)
    subst c
    exact insideEq rfl (g.sameMarked x p.left mb md h k)
  rw [Nat.two_mul]
  apply (l.union r).mono
  rintro p ⟨w, y, h, a, b, m⟩
  exact m.imp (fun e => ⟨⟨w, y, h, a, b⟩, e⟩) (fun e => ⟨⟨w, y, h, a, b⟩, e⟩)

end GraphLaws

#print axioms GraphLaws.heavyCount
#print axioms GraphLaws.markedCount

namespace GraphLaws

variable (g : GraphLaws adj) (x : V)

private theorem lightColumns (a y : V) :
    Bounded (fun p : Inside V => p.first = a ∧ x ≠ y ∧ ¬ Heavy adj x y ∧
      adj x p.last ∧ adj y p.last) 4 := by
  intro ps nd ok
  by_cases small : ps.length ≤ 4
  · exact small
  have large : 5 ≤ (ps.map Inside.last).length := by rw [List.length_map]; omega
  have unique : (ps.map Inside.last).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {p q} hp hq ne eq =>
      ne (insideEq ((ok p hp).1.trans (ok q hq).1.symm) eq)) nd
  have common : ∀ b ∈ ps.map Inside.last, adj x b ∧ adj y b := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact (ok _ hp).2.2.2
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps (show ps ≠ [] from by
    intro h; simp [h] at small)
  exact False.elim ((ok p hp).2.2.1 ⟨(ok p hp).2.1, _, unique, large, common⟩)

include g

private theorem squarePath {a b y : V} (xa : adj x a) (xb : adj x b) (ab : a ≠ b)
    (xy : x ≠ y) (ya : adj y a) (yb : adj y b) : [a,y,b,x].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
  exact ⟨⟨(g.ne ya).symm, ab, (g.ne xa).symm⟩, ⟨g.ne yb, xy.symm⟩,
    (g.ne xb).symm, by simp⟩

/-- For fixed x,a choose one square a,y,b,x. Any other such square meets
    y or b internally. In each of two positions there are at most four
    possible opposite neighbours, plus the two fixed vertices. -/
theorem squareCount (s : List V) (allN : ∀ a, adj x a → a ∈ s) :
    Bounded (fun p => Wedge adj x p ∧ p.first ≠ p.last ∧ LightSquare adj p.first x p.last)
      (10 * s.length) := by
  apply Bounded.rows Inside.first s (fun _ hp => allN _ hp.1.left)
  intro a
  by_cases existsSq : ∃ b y, adj x a ∧ adj x b ∧ a ≠ b ∧ x ≠ y ∧ adj y a ∧ adj y b
  · obtain ⟨b,y,xa,xb,ab,xy,ya,yb⟩ := existsSq
    have path := g.squarePath x xa xb ab xy ya yb
    have fixed : ∀ t : V, Bounded (fun p : Inside V => p.first = a ∧ p.last = t) 1 :=
      fun _ => Bounded.single fun _ _ h k =>
        insideEq (h.1.trans k.1.symm) (h.2.trans k.2.symm)
    apply (((lightColumns (adj := adj) x a y).union (fixed y)).union
      ((lightColumns (adj := adj) x a b).union (fixed b))).mono
    rintro ⟨c,d⟩ ⟨⟨w,cd,_,z,xz,zc,zd,light⟩,(e : c = a)⟩
    subst c
    have other := g.squarePath x w.left w.right cd xz zc zd
    have hit := intersectPaths g.free path other (g.sym ya) yb (g.sym xb) w.right
      (g.sym zd) zc
    rcases hit with rfl | rfl | rfl | rfl
    · exact .inl (.inl ⟨rfl,xz,light,w.right,zd⟩)
    · exact .inl (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,xz,light,w.right,zd⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  · intro ps _ ok
    match ps with
    | [] => simp
    | p :: tail =>
      obtain ⟨⟨w,cd,_,z,xz,zc,zd,_⟩,rfl⟩ := ok p (by simp)
      exact False.elim (existsSq ⟨_,_,w.left,w.right,cd,xz,zc,zd⟩)

end GraphLaws

#print axioms GraphLaws.squareCount

namespace GraphLaws

variable (g : GraphLaws adj) (x : V)
include g

/-- If every vertex in a nonempty subset of the neighbourhood had four
    neighbours there, a greedy five-vertex path would close a six-cycle. -/
private theorem lowDegree (s : List V) (ne : s ≠ []) (sub : ∀ a ∈ s, adj x a) :
    ∃ a ∈ s, ∃ t : List V, t.length ≤ 3 ∧ ∀ b ∈ s, adj a b → b ∈ t := by
  apply Classical.byContradiction
  intro none
  have grow : ∀ a ∈ s, ∀ t : List V, t.length ≤ 3 → ∃ b ∈ s, adj a b ∧ b ∉ t := by
    intro a ha t len
    apply Classical.byContradiction
    intro stop
    exact none ⟨a, ha, t, len, fun b hb ab =>
      Classical.byContradiction fun fresh => stop ⟨b,hb,ab,fresh⟩⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil s ne
  obtain ⟨b,hb,ab,_⟩ := grow a ha [] (by simp)
  obtain ⟨c,hc,bc,nc⟩ := grow b hb [a] (by simp)
  obtain ⟨d,hd,cd,nd⟩ := grow c hc [a,b] (by simp)
  obtain ⟨e,he,de,ne'⟩ := grow d hd [a,b,c] (by simp)
  apply g.free (a := x) (b := a) (c := b) (d := c) (e := d) (f := e)
    _ (sub a ha) ab bc cd de (g.sym (sub e he))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nc nd ne'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
  exact ⟨⟨g.ne (sub a ha), g.ne (sub b hb), g.ne (sub c hc), g.ne (sub d hd), g.ne (sub e he)⟩,
    ⟨g.ne ab, Ne.symm nc, Ne.symm nd.1, Ne.symm ne'.1⟩,
    ⟨g.ne bc, Ne.symm nd.2, Ne.symm ne'.2.1⟩,
    ⟨g.ne cd, Ne.symm ne'.2.2⟩, g.ne de, by simp⟩

theorem triangleCount (s : List V) (sub : ∀ a ∈ s, adj x a) :
    Bounded (fun p : Inside V => p.first ∈ s ∧ p.last ∈ s ∧ adj p.first p.last)
      (6 * s.length) := by
  classical
  by_cases empty : s = []
  · intro ps _ ok
    match ps with
    | [] => simp
    | p :: tail => exact False.elim (by simpa [empty] using (ok p (by simp)).1)
  obtain ⟨a,ha,t,len,cover⟩ := g.lowDegree x s empty sub
  have smaller := triangleCount (s.erase a)
    (fun b hb => sub b (List.mem_of_mem_erase hb))
  have left : Bounded (fun p : Inside V => p.first = a ∧ p.last ∈ t) t.length :=
    Bounded.injection Inside.last t (fun _ hp => hp.2)
      fun _ _ hp hq => insideEq (hp.1.trans hq.1.symm)
  have right : Bounded (fun p : Inside V => p.last = a ∧ p.first ∈ t) t.length :=
    Bounded.injection Inside.first t (fun _ hp => hp.2)
      fun _ _ hp hq eq => insideEq eq (hp.1.trans hq.1.symm)
  intro ps nd ok
  have count := ((left.union right).union smaller) ps nd fun p hp => by
    obtain ⟨u,v,e⟩ := ok p hp
    by_cases h : p.first = a
    · exact .inl (.inl ⟨h,cover _ v (h ▸ e)⟩)
    by_cases k : p.last = a
    · exact .inl (.inr ⟨k,cover _ u (g.sym (k ▸ e))⟩)
    exact .inr ⟨(List.mem_erase_of_ne h).mpr u, (List.mem_erase_of_ne k).mpr v, e⟩
  rw [List.length_erase_of_mem ha] at count
  have := List.length_pos_iff.mpr empty
  omega
termination_by s.length
decreasing_by
  classical
  rw [List.length_erase_of_mem ha]
  have := List.length_pos_iff.mpr empty
  omega

end GraphLaws

#print axioms GraphLaws.triangleCount

/-- For the complete neighbourhood list s, at most 20 times its length
    ordered walks fail to survive, including immediate reversals. -/
theorem badCount (g : GraphLaws adj) (x : V) (s : List V)
    (neighbours : ∀ a, a ∈ s ↔ adj x a) :
    Bounded (fun p => Wedge adj x p ∧ ¬ Survives adj p.first x p.last) (20 * s.length) := by
  have allN := fun a => (neighbours a).mpr
  have back : Bounded (fun p : Inside V => p.first ∈ s ∧ p.first = p.last) s.length :=
    Bounded.injection Inside.first s (fun _ hp => hp.1)
      fun _ _ hp hq eq => insideEq eq (hp.2.symm.trans (eq.trans hq.2))
  have tri := g.triangleCount x s (fun a => (neighbours a).mp)
  have heavy := g.heavyCount x s allN
  have square := g.squareCount x s allN
  have mark := g.markedCount x s allN
  rw [show 20 * s.length = s.length + (6 * s.length +
    (s.length + (10 * s.length + 2 * s.length))) by omega]
  apply (back.union (tri.union (heavy.union (square.union mark)))).mono
  rintro p ⟨w, bad⟩
  have a := allN _ w.left
  have b := allN _ w.right
  by_cases rev : p.first = p.last
  · exact .inl ⟨a,rev⟩
  right
  by_cases closes : adj p.first p.last
  · exact .inl ⟨a,b,closes⟩
  right
  by_cases h : Heavy adj p.first p.last
  · exact .inl ⟨w,h⟩
  right
  by_cases sq : LightSquare adj p.first x p.last
  · exact .inl ⟨w,rev,sq⟩
  exact .inr ⟨w,Classical.byContradiction fun m => bad ⟨w.left,w.right,rev,closes,h,sq,m⟩⟩

theorem goodOfSurvives (g : GraphLaws adj) {p : Inside V}
    (l : Survives adj u p.first p.last) (r : Survives adj p.first p.last v) :
    Good adj u v p := by
  refine ⟨?_,l,r⟩
  have uv : u ≠ v := by
    rintro rfl
    exact l.noTriangle (g.sym r.right)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
  exact ⟨⟨(g.ne l.left).symm,l.distinct,uv⟩, ⟨g.ne l.right,r.distinct⟩,
    g.ne r.right, by simp⟩

#print axioms badCount
#print axioms goodOfSurvives

/-! Construct a genuine orientation extending all unopposed requests.
    Choice selects one endpoint of each unordered pair for ties. -/

def Orientation (adj arrow : V → V → Prop) : Prop :=
  (∀ a b, adj a b ↔ arrow a b ∨ arrow b a) ∧
  (∀ a b, arrow a b → ¬ arrow b a)

private noncomputable def tieBreak (a b : V) : V :=
  Classical.choose (show ∃ z, z = a ∨ z = b from ⟨a,.inl rfl⟩)

private theorem tieSymm (a b : V) : tieBreak a b = tieBreak b a := by
  unfold tieBreak
  congr 1
  funext z
  exact propext or_comm

theorem orientationExists (g : GraphLaws adj) :
    ∃ arrow, Orientation adj arrow ∧ Respects adj arrow := by
  let force := fun a b => Request adj a b ∧ ¬ Request adj b a
  let dir := fun a b => adj a b ∧ (force a b ∨ (¬ force b a ∧ tieBreak a b = a))
  refine ⟨dir, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    constructor
    · intro ab
      by_cases f : force a b
      · exact .inl ⟨ab,.inl f⟩
      by_cases h : force b a
      · exact .inr ⟨g.sym ab,.inl h⟩
      have pick : tieBreak a b = a ∨ tieBreak a b = b :=
        Classical.choose_spec (show ∃ z, z = a ∨ z = b from ⟨a,.inl rfl⟩)
      exact pick.imp (fun e => ⟨ab,.inr ⟨h,e⟩⟩)
        (fun e => ⟨g.sym ab,.inr ⟨f,(tieSymm b a).trans e⟩⟩)
    · exact fun h => h.elim (fun d => d.1) (fun d => g.sym d.1)
  · rintro a b ⟨ab,f|⟨nh,pa⟩⟩ ⟨_,h|⟨nf,pb⟩⟩
    · exact f.2 h.1
    · exact nf f
    · exact nh h
    · exact g.ne ab (pa.symm.trans ((tieSymm a b).trans pb))
  · intro a b req unmarked
    exact ⟨req.1,.inl ⟨req, fun back => unmarked ⟨req,back⟩⟩⟩

#print axioms orientationExists

/-- The graph reduction, with no assumed direction, intersection property,
    degree bound or regularity. Lists of walks use ordered endpoint pairs
    for two steps and ordered internal pairs for three steps. -/
theorem graphReduction (g : GraphLaws adj) :
    ∃ arrow, Orientation adj arrow ∧ Respects adj arrow ∧
      (∀ x (s : List V), (∀ a, a ∈ s ↔ adj x a) →
        Bounded (fun p => Wedge adj x p ∧ ¬ Survives adj p.first x p.last)
          (20 * s.length)) ∧
      (∀ u v (paths : List (Inside V)), paths.Nodup →
        (∀ p ∈ paths, Survives adj u p.first p.last ∧ Survives adj p.first p.last v) →
        paths.length ≤ 2 ∧
        ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Outward arrow u v p) := by
  obtain ⟨arrow, orient, respect⟩ := orientationExists g
  refine ⟨arrow, orient, respect, badCount g, ?_⟩
  intro u v paths nd ok
  exact goodMultiplicity g respect paths nd fun p hp =>
    goodOfSurvives g (ok p hp).1 (ok p hp).2

#print axioms graphReduction

end Hexagon
