module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
section -- Counts

/-!
Finite counts in an enumerated lattice. A subgroup is a point of S and
its isomorphism type is a point of T. No linear ordering of S is assumed.
All sums and quotients here are in Nat. The last division is proved exact.
-/
namespace Dicyclic.Counts

private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

private theorem total_zero {X : Type} (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

private theorem total_add {X : Type} (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega

private theorem total_single {X : Type} [DecidableEq X] (xs : List X)
    (h : xs.Nodup) (p : X) (f : X → Nat) :
    total xs (fun x => if p = x then f x else 0) = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    specialize ih hxs
    change (if p = x then f x else 0) + total xs _ = _
    rw [ih]
    by_cases hp : p = x
    · subst p
      simp [hx]
    · simp [hp]

/-- A finite list of all objects, with each object occurring once. -/
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items

namespace Domain
variable {X Y : Type}

def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum

theorem congr (A : Domain X) {f g : X → Nat} (h : ∀ x, f x = g x) :
    A.sum f = A.sum g := by rw [funext h]

theorem add (A : Domain X) (f g : X → Nat) :
    A.sum (fun x => f x + g x) = A.sum f + A.sum g :=
  total_add A.items f g

theorem mulRight (A : Domain X) (f : X → Nat) (k : Nat) :
    A.sum (fun x => f x * k) = A.sum f * k := by
  unfold sum
  induction A.items with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, ih]

theorem mulLeft (A : Domain X) (k : Nat) (f : X → Nat) :
    A.sum (fun x => k * f x) = k * A.sum f := by
  simp only [Nat.mul_comm k, mulRight]

theorem swap (A : Domain X) (B : Domain Y) (f : X → Y → Nat) :
    A.sum (fun x => B.sum (f x)) = B.sum (fun y => A.sum (fun x => f x y)) := by
  unfold sum
  induction A.items with
  | nil => simpa only [total, List.map_nil, List.sum_nil] using (total_zero B.items).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (total_add B.items (f x) (fun y => (xs.map (fun z => f z y)).sum)).symm

theorem single [DecidableEq X] (A : Domain X) (p : X) (f : X → Nat) :
    A.sum (fun x => if p = x then f x else 0) = f p :=
  (total_single A.items A.distinct p f).trans (ite_eq_left (A.complete p))

theorem split [DecidableEq Y] (A : Domain X) (B : Domain Y) (t : X → Y) (f : X → Nat) :
    A.sum f = B.sum (fun y => A.sum (fun x => if t x = y then f x else 0)) := by
  rw [swap]
  exact A.congr fun x => (B.single (t x) (fun _ => f x)).symm

/-- Number of selected objects of a specified type. -/
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) :=
  A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)

theorem group [DecidableEq Y] (A : Domain X) (B : Domain Y) (t : X → Y) (p : X → Bool)
    (w : Y → Nat) :
    A.sum (fun x => if p x then w (t x) else 0) =
    B.sum (fun y => A.count t p y * w y) := by
  rw [A.split B t]
  apply B.congr
  intro y
  unfold count
  rw [← mulRight]
  apply A.congr
  intro x
  by_cases h : t x = y <;> cases p x <;> simp [h]

end Domain

namespace Domain

open Lean.Grind
variable {X Y Z : Type}

/-- Number of objects. -/
def card (A : Domain X) := A.sum fun _ => 1

theorem const (A : Domain X) (k : Nat) : A.sum (fun _ => k) = A.card * k := by
  simpa only [Nat.one_mul, card] using A.mulRight (fun _ => 1) k

/-- Reindexing a finite sum under a permutation. -/
theorem reindex [DecidableEq X] (A : Domain X) (f g : X → X)
    (lf : ∀ x, g (f x) = x) (rf : ∀ x, f (g x) = x) (w : X → Nat) :
    A.sum (fun x => w (f x)) = A.sum w := by
  rw [A.split A f]
  apply A.congr
  intro y
  refine Eq.trans ?_ (A.single (g y) (fun _ => w y))
  apply A.congr
  intro x
  by_cases h : f x = y
  · rw [← h, lf]
    simp
  · have hx : g y ≠ x := by
      intro e
      rw [← e, rf] at h
      exact h rfl
    simp [h, hx]

variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]

theorem translate (A : Domain X) (w : X → Nat) (a : X) :
    A.sum (fun x => w (x + a)) = A.sum w :=
  A.reindex (fun x => x + a) (fun x => x - a)
    (by intro x; grind) (by intro x; grind) w

/-- Uniform pushforward of a finite group under a surjective additive map.
Average the translated sum in two orders. -/
theorem uniform (A : Domain X) (B : Domain Y) (f : X → Y)
    (additive : ∀ x a, f (x + a) = f x + f a)
    (onto : ∀ y, ∃ a, f a = y) (w : Y → Nat) :
    A.sum (fun x => w (f x)) * B.card = A.card * B.sum w := by
  rw [Nat.mul_comm, ← B.const, ← A.const]
  refine Eq.trans ?_ (Eq.trans (B.swap A (fun y x => w (f x + y))) ?_)
  · apply B.congr
    intro y
    obtain ⟨a, rfl⟩ := onto y
    simpa only [additive] using (A.translate (fun x => w (f x)) a).symm
  · apply A.congr
    intro x
    simpa only [AddCommMonoid.add_comm (f x)] using B.translate w (f x)

/-- For cosets modulo U and V, f projects modulo U+V. The other map g
can even be arbitrary. This proves the difference count without assuming
equal fibers. -/
theorem differences (A : Domain X) (C : Domain Z) (B : Domain Y)
    (f : X → Y) (g : Z → Y)
    (additive : ∀ x a, f (x + a) = f x + f a)
    (onto : ∀ y, ∃ a, f a = y) (w : Y → Nat) :
    A.sum (fun x => C.sum (fun z => w (f x - g z))) * B.card =
    A.card * C.card * B.sum w := by
  rw [A.swap, ← C.mulRight, Nat.mul_comm A.card, Nat.mul_assoc, ← C.const]
  apply C.congr
  intro z
  rw [A.uniform B f additive onto (fun y => w (y - g z))]
  rw [show B.sum (fun y => w (y - g z)) = B.sum w from
    by simpa only [AddCommGroup.sub_eq_add_neg] using B.translate w (-(g z))]

end Domain

/-- The needed properties of a subgroup lattice. The data include a
representative for every realized shape. Homogeneity only requires that
isomorphic subgroups contain the same number of subgroups of each shape. -/
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)

namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)

/-- Number of type b subgroups in a group of type a. -/
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b

/-- Weight of a lattice point, including the choice of a coset. -/
def wt (u : S) := M.index (M.tag u)

theorem collect (d : S) (w : T → Nat) :
    M.points.sum (fun u => if M.below u d then w (M.tag u) else 0) =
    M.shapes.sum (fun t => M.n (M.tag d) t * w t) := by
  rw [M.points.group M.shapes M.tag (fun u => M.below u d) w]
  apply M.shapes.congr
  intro t
  rw [M.homogeneous d (M.rep (M.tag d)) (M.rep_tag _).symm t]
  rfl

theorem collect_top (w : T → Nat) :
    M.points.sum (fun u => w (M.tag u)) =
    M.shapes.sum (fun t => M.n (M.tag M.top) t * w t) := by
  simpa only [M.below_top, ite_true] using M.collect M.top w

/-- The number of external subgroups in the coset parametrization. -/
theorem external_count :
    M.points.sum M.wt = M.shapes.sum (fun t => M.n (M.tag M.top) t * M.index t) :=
  M.collect_top M.index

variable [DecidableEq S]

/-- Sum over ordered pairs with specified join, prior to collecting by type. -/
def fiber (f : S → S → Nat) (d : S) :=
  M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0

def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d

def F (t : T) := M.mass (M.rep t)

theorem regroup (f : S → S → Nat) (g : S → Nat) :
    M.points.sum (fun d => M.fiber f d * g d) =
    M.points.sum (fun u => M.points.sum (fun v => f u v * g (M.join u v))) := by
  unfold fiber
  simp only [← Domain.mulRight]
  rw [Domain.swap]
  apply M.points.congr
  intro u
  rw [Domain.swap]
  apply M.points.congr
  intro v
  have h := M.points.single (M.join u v) (fun d => f u v * g d)
  refine Eq.trans ?_ h
  apply M.points.congr
  intro d
  by_cases e : M.join u v = d <;> simp [e]


/-- The cumulative join mass on a principal ideal factors as a square. -/
theorem cumulative (d : S) :
    M.points.sum (fun x => if M.below x d then M.mass x else 0) =
    (M.shapes.sum fun t => M.n (M.tag d) t * M.index t) ^ 2 := by
  have h := M.regroup (fun u v => M.wt u * M.wt v)
    (fun x => if M.below x d then 1 else 0)
  rw [← M.collect d M.index, Nat.pow_two]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply M.points.congr
    intro x
    cases M.below x d <;> simp [mass]
  · rw [← Domain.mulRight]
    apply M.points.congr
    intro u
    rw [← Domain.mulLeft]
    apply M.points.congr
    intro v
    by_cases hu : M.below u d = true <;> by_cases hv : M.below v d = true <;>
      simp [M.join_le, hu, hv, wt]

def properSum (t : T) :=
  M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))

def allPairs (t : T) :=
  (M.shapes.sum fun b => M.n t b * M.index b) ^ 2

private theorem peel (d : S)
    (ih : ∀ x, M.order (M.tag x) < M.order (M.tag d) → M.mass x = M.F (M.tag x)) :
    M.mass d + M.properSum (M.tag d) = M.allPairs (M.tag d) := by
  have h : M.points.sum (fun x => if M.below x d then M.mass x else 0) =
      M.mass d + M.properSum (M.tag d) := by
    unfold properSum
    rw [← M.collect d (fun t => if M.order t < M.order (M.tag d) then M.F t else 0)]
    conv => rhs; lhs; rw [← M.points.single d M.mass]
    rw [← Domain.add]
    apply M.points.congr
    intro x
    by_cases hxd : x = d
    · subst x
      simp [M.refl]
    · by_cases hle : M.below x d = true
      · have hlt := M.strict x d hle hxd
        simp [Ne.symm hxd, hle, hlt, ih x hlt]
      · simp [Ne.symm hxd, hle]
  exact h.symm.trans (M.cumulative d)

/-- The join mass is constant on each isomorphism type, even when
quotient types of two embeddings differ. -/
theorem mass_by_type (d : S) : M.mass d = M.F (M.tag d) := by
  suffices ∀ k x, M.order (M.tag x) = k → M.mass x = M.F (M.tag x) from this _ d rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    have low : ∀ y, M.order (M.tag y) < k → M.mass y = M.F (M.tag y) :=
      fun y hy => ih _ hy y rfl
    have hx' := M.peel x (hx.symm ▸ low)
    have hr : M.order (M.tag (M.rep (M.tag x))) = k := by rw [M.rep_tag, hx]
    have hr' := M.peel (M.rep (M.tag x)) (hr.symm ▸ low)
    rw [M.rep_tag] at hr'
    exact Nat.add_right_cancel (hx'.trans hr'.symm)

/-- The subtraction in the type recurrence is never truncated. -/
theorem mass_identity (t : T) : M.F t + M.properSum t = M.allPairs t := by
  have h := M.peel (M.rep t) (fun x _ => M.mass_by_type x)
  rw [M.rep_tag] at h
  exact h

theorem mass_recurrence (t : T) :
    M.F t = (M.shapes.sum fun b => M.n t b * M.index b) ^ 2 -
      M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0)) := by
  change M.F t = M.allPairs t - M.properSum t
  rw [← M.mass_identity, Nat.add_sub_cancel]

omit [DecidableEq S] in
theorem top_count (t : T) :
    M.points.sum (fun d => if M.tag d = t then 1 else 0) = M.n (M.tag M.top) t := by
  unfold n
  rw [← M.homogeneous M.top (M.rep (M.tag M.top)) (M.rep_tag _).symm t]
  simp [Domain.count, M.below_top]

/-- Number of overgroups of d of relative index two. -/
def above (d : S) :=
  M.points.sum fun e =>
    if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0

omit [DecidableEq S] in
/-- Count incidences with a lower point of type t, first by the lower
point and then by the upper point. Only the latter count needs uniformity. -/
theorem chains (t : T) :
    M.points.sum (fun d => if M.tag d = t then M.above d else 0) =
    M.shapes.sum (fun b => M.n (M.tag M.top) b *
      (if M.order b = 2 * M.order t then M.n b t else 0)) := by
  let g := fun b => if M.order b = 2 * M.order t then M.n b t else 0
  rw [← M.collect_top g]
  let inc := fun d e =>
    if M.tag d = t ∧ M.below d e = true ∧ M.order (M.tag e) = 2 * M.order t then 1 else 0
  refine Eq.trans ?_ (Eq.trans (M.points.swap M.points inc) ?_)
  · apply M.points.congr
    intro d
    by_cases h : M.tag d = t
    · simp [inc, above, h]
    · simp only [inc, h, false_and, ite_false]
      exact (total_zero M.points.items).symm
  · apply M.points.congr
    intro e
    unfold g n
    rw [← M.homogeneous e (M.rep (M.tag e)) (M.rep_tag _).symm t]
    by_cases h : M.order (M.tag e) = 2 * M.order t
    · simp [inc, h, Domain.count]
    · simp only [inc, h, and_false, ite_false]
      exact total_zero M.points.items

def chainFactor (t : T) :=
  M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b *
    (if M.order b = 2 * M.order t then M.n b t else 0))

omit [DecidableEq S] in
theorem chain_factor (t : T) :
    M.points.sum (fun d => if M.tag d = t then 1 + M.above d else 0) =
    M.chainFactor t := by
  unfold chainFactor
  rw [← M.top_count, ← M.chains, ← Domain.add]
  apply M.points.congr
  intro d
  by_cases h : M.tag d = t <;> simp [h]

omit [DecidableEq S] in
theorem weighted_chains (w : T → Nat) :
    M.points.sum (fun d => w (M.tag d) * (1 + M.above d)) =
    M.shapes.sum (fun t => w t * M.chainFactor t) := by
  rw [M.points.split M.shapes M.tag]
  apply M.shapes.congr
  intro t
  rw [← M.chain_factor, ← Domain.mulLeft]
  apply M.points.congr
  intro d
  by_cases h : M.tag d = t <;> simp [h]

/-- Size of each fiber of the difference map on the two coset spaces. -/
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)

omit [DecidableEq S] in
theorem scale_exact (u v : S) :
    M.scale u v * M.wt (M.join u v) = M.wt u * M.wt v := by
  have h := ((M.join_le u v _).mp (M.refl _)).1
  exact Nat.div_mul_cancel (Nat.dvd_mul_right_of_dvd (M.divides _ _ h) _)

theorem fiber_scale (d : S) :
    M.fiber M.scale d * M.wt d = M.mass d := by
  unfold mass fiber
  rw [← Domain.mulRight]
  apply M.points.congr
  intro u
  rw [← Domain.mulRight]
  apply M.points.congr
  intro v
  by_cases h : M.join u v = d
  · subst d
    simpa only [ite_true] using M.scale_exact u v
  · simp [h]

theorem exact_divisor (t : T) : M.index t ∣ M.F t := by
  refine ⟨M.fiber M.scale (M.rep t), ?_⟩
  have h := M.fiber_scale (M.rep t)
  unfold wt at h
  rw [M.rep_tag, Nat.mul_comm] at h
  exact h.symm

theorem scale_by_type (d : S) :
    M.fiber M.scale d = M.F (M.tag d) / M.index (M.tag d) := by
  rw [← M.mass_by_type d, ← M.fiber_scale d, Nat.mul_comm]
  exact (Nat.mul_div_cancel_left _ (M.positive _)).symm

/-- The type-only sum of the numbers of successful external pairs.
The hypothesis expresses the difference-map count before grouping.
No hypothesis that an individual overgroup count is type-invariant is used. -/
theorem external_pairs (ok : S → S → Nat)
    (diff : ∀ u v, ok u v * M.wt (M.join u v) =
      M.wt u * M.wt v * (1 + M.above (M.join u v))) :
    M.points.sum (fun u => M.points.sum (ok u)) =
    M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  rw [← M.weighted_chains (fun t => M.F t / M.index t)]
  simp only [← M.scale_by_type]
  rw [M.regroup M.scale (fun d => 1 + M.above d)]
  apply M.points.congr
  intro u
  apply M.points.congr
  intro v
  apply Nat.eq_of_mul_eq_mul_right (M.positive (M.tag (M.join u v)))
  change ok u v * M.wt (M.join u v) = _ * M.wt (M.join u v)
  rw [diff, Nat.mul_right_comm (M.scale u v), M.scale_exact]


end Model

/-- A relation defining a bijection of two selected subsets permits
counting on either side, without an arbitrary choice of representatives. -/
theorem matching {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Domain X) (B : Domain Y) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q]
    (rel : X → Y → Prop) [∀ x y, Decidable (rel x y)]
    (range : ∀ x y, rel x y → p x ∧ q y)
    (left : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z)
    (right : ∀ y, q y → ∃ x, ∀ v, rel v y ↔ x = v) :
    A.sum (fun x => if p x then 1 else 0) = B.sum (fun y => if q y then 1 else 0) := by
  refine Eq.trans ?_ (Eq.trans (A.swap B (fun x y => if rel x y then 1 else 0)) ?_)
  · apply A.congr
    intro x
    by_cases hx : p x
    · obtain ⟨y, hy⟩ := left x hx
      simp only [hy, hx, ite_true]
      exact (B.single y (fun _ => 1)).symm
    · have h : ∀ y, ¬rel x y := fun y hxy => hx (range x y hxy).1
      simp only [hx, h, ite_false]
      exact (total_zero B.items).symm
  · apply B.congr
    intro y
    by_cases hy : q y
    · obtain ⟨x, hx⟩ := right y hy
      simp only [hx, hy, ite_true]
      exact A.single x (fun _ => 1)
    · have h : ∀ x, ¬rel x y := fun x hxy => hy (range x y hxy).2
      simp only [hy, h, ite_false]
      exact total_zero A.items

namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]

def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat :=
  if x + x = 0 then 1 else 0

def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0

def covers (d e : S) : Prop :=
  M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)

instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance

instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance

/-- Quotient domains and the incidence relation between nonzero involutions
of a quotient and its relative index-two overgroups. The two projection
maps take a pair of cosets to the quotient at their join. -/
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y

variable {M Q} (L : M.Quotients Q)

def Quotients.good (u v : S) : Nat :=
  (L.space u).sum fun x => (L.space v).sum fun y => doubleZero
    (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x -
     L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)

variable [DecidableEq S]

theorem Quotients.involutions (d : S) :
    (L.space d).sum doubleZero = 1 + M.above d := by
  letI := L.link_dec d
  have h := matching (L.space d) M.points invElt (M.covers d)
    (L.link d) (L.link_range d) (L.link_up d) (L.link_down d)
  change _ = 1 + M.points.sum (fun e => if M.covers d e then 1 else 0)
  rw [← h]
  have hz := (L.space d).single 0 (fun _ => 1)
  refine Eq.trans ?_ (congrArg (fun k => k + _) hz)
  rw [← Domain.add]
  apply Domain.congr
  intro x
  by_cases hx : x = 0
  · subst x
    simp [doubleZero, invElt, AddCommMonoid.zero_add]
  · simp [Ne.symm hx, doubleZero, invElt, hx]

theorem Quotients.success_at (u v : S) :
    L.good u v * M.wt (M.join u v) =
      M.wt u * M.wt v * (1 + M.above (M.join u v)) := by
  have h := (M.join_le u v _).mp (M.refl _)
  have g := (L.space u).differences (L.space v) (L.space (M.join u v))
    (L.project u _ h.1) (L.project v _ h.2)
    (L.additive u _ h.1) (L.onto u _ h.1) doubleZero
  rw [L.cardinality, L.cardinality, L.cardinality, L.involutions] at g
  exact g

/-- The external-pair type formula from the double-zero difference test.
The quotient data record no pair counts and no probabilities. -/
theorem Quotients.success :
    M.points.sum (fun u => M.points.sum (L.good u)) =
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) :=
  M.external_pairs L.good L.success_at

end Model
end Dicyclic.Counts

end
section -- Groups

/-!
The inversion extension of an additive abelian group with a distinguished
square z.  IntModule is Lean's bundled additive abelian group with integer
multiples.  None of the structural results require finiteness.
-/
namespace Dicyclic.Inversion

open Lean.Grind

variable {A : Type} [IntModule A]

/-- The second coordinate records membership in the outside coset. -/
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)

def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)

variable {z : A}

theorem mul_assoc (hz : z + z = 0) (g h k : A × Bool) :
    mul z (mul z g h) k = mul z g (mul z h k) := by
  rcases g with ⟨a, _ | _⟩ <;> rcases h with ⟨b, _ | _⟩ <;>
    rcases k with ⟨c, _ | _⟩ <;> simp [mul] <;> grind

theorem one_mul (z : A) (g : A × Bool) : mul z (0, false) g = g := by
  rcases g with ⟨a, i⟩
  simp [mul, AddCommMonoid.zero_add]

theorem mul_one (z : A) (g : A × Bool) : mul z g (0, false) = g := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul] <;> grind

theorem inv_mul (hz : z + z = 0) (g : A × Bool) :
    mul z (inv z g) g = (0, false) := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul, inv] <;> grind

theorem mul_inv (z : A) (g : A × Bool) :
    mul z g (inv z g) = (0, false) := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul, inv] <;> grind

theorem square (z a : A) : mul z (a, true) (a, true) = (z, false) := by
  simp [mul, AddCommGroup.sub_self, AddCommMonoid.zero_add]

theorem inverts (z a x : A) :
    mul z (mul z (x, true) (a, false)) (inv z (x, true)) = (-a, false) := by
  simp [mul, inv]
  grind

/-- Subgroups are predicates closed under the displayed group operations. -/
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)

structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)

variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}

theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact hU.plus ha (hU.neg hb)

def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)

def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False

/-- The base part U and the outside coset x + U. -/
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)

theorem Sub.base (hH : Sub z H) : Base (trace H) where
  zero := hH.one
  plus := fun {a b} ha hb => hH.mul_mem (a := (a, false)) (b := (b, false)) ha hb
  neg := fun {a} ha => hH.inv_mem (a := (a, false)) ha

theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) where
  one := hU.zero
  mul_mem := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ha hb <;> simp [inner] at ha hb
    exact hU.plus ha hb
  inv_mem := by
    rintro ⟨a, _ | _⟩ ha <;> simp [inner] at ha
    exact hU.neg ha

theorem outer_self (hU : Base U) (x : A) : outer U x (x, true) := by
  simp [outer, AddCommGroup.sub_self, hU.zero]

theorem outer_sub (hU : Base U) (uz : U z) (x : A) : Sub z (outer U x) where
  one := hU.zero
  mul_mem := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ha hb <;> simp only [outer, mul] at *
    · exact hU.plus ha hb
    · rw [show a + b - x = a + (b - x) by grind]
      exact hU.plus ha hb
    · rw [show a - b - x = (a - x) - b by grind]
      exact hU.minus ha hb
    · rw [show a - b + z = (a - x) - (b - x) + z by grind]
      exact hU.plus (hU.minus ha hb) uz
  inv_mem := by
    rintro ⟨a, _ | _⟩ ha <;> simp only [outer, inv] at *
    · exact hU.neg ha
    · rw [show a + z - x = (a - x) + z by grind]
      exact hU.plus ha uz

theorem Sub.square_mem (hH : Sub z H) (hx : H (x, true)) : trace H z := by
  have h := hH.mul_mem hx hx
  rw [square] at h
  exact h

theorem Sub.outer_eq (hH : Sub z H) (hx : H (x, true)) :
    H = outer (trace H) x := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · apply propext
    change H (a, true) ↔ H (a - x, false)
    constructor
    · intro ha
      have h := hH.mul_mem ha (hH.inv_mem hx)
      simp only [inv, mul, show a - (x + z) + z = a - x by grind] at h
      exact h
    · intro ha
      have h := hH.mul_mem ha hx
      simp only [mul, AddCommGroup.sub_add_cancel] at h
      exact h

omit [IntModule A] in
theorem Sub.inner_eq (no : ∀ a, ¬H (a, true)) :
    H = inner (trace H) := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · exact propext (iff_false_intro (no a))

theorem subgroup_iff (z : A) (H : A × Bool → Prop) :
    Sub z H ↔ (∃ U, Base U ∧ H = inner U) ∨
      (∃ U x, Base U ∧ U z ∧ H = outer U x) := by
  constructor
  · intro hH
    by_cases h : ∃ x, H (x, true)
    · obtain ⟨x, hx⟩ := h
      exact .inr ⟨trace H, x, hH.base, hH.square_mem hx, hH.outer_eq hx⟩
    · exact .inl ⟨trace H, hH.base, Sub.inner_eq (fun a ha => h ⟨a, ha⟩)⟩
  · rintro (⟨U, hU, rfl⟩ | ⟨U, x, hU, uz, rfl⟩)
    · exact inner_sub z hU
    · exact outer_sub hU uz x

theorem outer_eq_iff (hU : Base U) (x y : A) :
    outer U x = outer V y ↔ U = V ∧ U (x - y) := by
  constructor
  · intro he
    have huv : U = V := funext fun a => congrFun he (a, false)
    subst V
    have hx := outer_self hU x
    rw [he] at hx
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hxy⟩
    funext g
    rcases g with ⟨a, _ | _⟩
    · rfl
    · apply propext
      change U (a - x) ↔ U (a - y)
      constructor
      · intro ha
        rw [show a - y = (a - x) + (x - y) by grind]
        exact hU.plus ha hxy
      · intro ha
        rw [show a - x = (a - y) - (x - y) by grind]
        exact hU.minus ha hxy

theorem inner_ne_outer (hV : Base V) (y : A) : inner U ≠ outer V y := by
  intro he
  have hy := outer_self hV y
  rw [← he] at hy
  exact hy

/-- Membership in the setwise product, without assuming it is a subgroup. -/
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop :=
  ∃ a b, H a ∧ K b ∧ mul z a b = g

def Permutes (z : A) (H K : A × Bool → Prop) : Prop :=
  ∀ g, SetProd z H K g ↔ SetProd z K H g

theorem Permutes.symm (hp : Permutes z H K) : Permutes z K H :=
  fun g => (hp g).symm

/-- The base subgroups commute setwise even with an arbitrary subset. -/
theorem inner_permutes (z : A) (hU : Base U) (K : A × Bool → Prop) :
    Permutes z (inner U) K := by
  intro g
  constructor
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩, ha, hb, rfl⟩
    cases i
    · change U a at ha
      cases j
      · exact ⟨(b, false), (a, false), hb, ha, by simp [mul, AddCommMonoid.add_comm]⟩
      · exact ⟨(b, true), (-a, false), hb, hU.neg ha, by simp [mul]; grind⟩
    · exact False.elim ha
  · rintro ⟨⟨b, j⟩, ⟨a, i⟩, hb, ha, rfl⟩
    cases i
    · change U a at ha
      cases j
      · exact ⟨(a, false), (b, false), ha, hb, by simp [mul, AddCommMonoid.add_comm]⟩
      · exact ⟨(-a, false), (b, true), hU.neg ha, hb, by simp [mul]; grind⟩
    · exact False.elim ha

/-- Membership in U + V. -/
def SumMem (U V : A → Prop) (d : A) : Prop :=
  ∃ u v, U u ∧ V v ∧ u + v = d

theorem SumMem.swap_neg (hU : Base U) (hV : Base V)
    (hd : SumMem U V (x - y + (x - y))) : SumMem V U (y - x + (y - x)) := by
  obtain ⟨u, v, hu, hv, he⟩ := hd
  exact ⟨-v, -u, hV.neg hv, hU.neg hu, by grind⟩

/-- Reorder an individual product by moving its discrepancy into the base. -/
theorem reverse_product (z : A) (hU : Base U) (hV : Base V)
    (hd : SumMem U V (x - y + (x - y))) {g : A × Bool}
    (hg : SetProd z (outer U x) (outer V y) g) :
    SetProd z (outer V y) (outer U x) g := by
  obtain ⟨u, v, hu, hv, he⟩ := hd
  obtain ⟨⟨a, i⟩, ⟨b, j⟩, ha, hb, rfl⟩ := hg
  cases i <;> cases j <;> simp only [outer] at ha hb
  · exact ⟨(b, false), (a, false), hb, ha, by simp [mul, AddCommMonoid.add_comm]⟩
  · exact ⟨(b, true), (-a, false), hb, hU.neg ha, by simp [mul]; grind⟩
  · exact ⟨(-b, false), (a, true), hV.neg hb, ha, by simp [mul]; grind⟩
  · refine ⟨(v - (b - y) + y, true), (-(a - x) - u + x, true), ?_, ?_, ?_⟩
    · simp only [outer, AddCommGroup.add_sub_cancel]
      exact hV.minus hv hb
    · simp only [outer, AddCommGroup.add_sub_cancel]
      exact hU.minus (hU.neg ha) hu
    · simp [mul]
      grind

/-- Necessity already follows by trying to reverse one pair of representatives. -/
theorem double_mem (hU : Base U) (hV : Base V) (uz : U z)
    (hp : Permutes z (outer U x) (outer V y)) :
    SumMem U V (x - y + (x - y)) := by
  have hg : SetProd z (outer U x) (outer V y) (x - y + z, false) :=
    ⟨(x, true), (y, true), outer_self hU x, outer_self hV y, rfl⟩
  obtain ⟨⟨b, i⟩, ⟨a, j⟩, hb, ha, he⟩ := (hp _).mp hg
  cases i <;> cases j <;> simp [outer, mul] at hb ha he
  · exact ⟨a - z + (a - z), b + b, hU.plus (hU.minus ha uz) (hU.minus ha uz),
      hV.plus hb hb, by grind⟩
  · exact ⟨-(a - x), b - y, hU.neg ha, hb, by grind⟩

/-- For two outside subgroups the condition is exactly 2(x-y) ∈ U+V.
The forward implication only needs the square to belong to U. -/
theorem outer_permutes_iff (hU : Base U) (hV : Base V) (uz : U z) (x y : A) :
    Permutes z (outer U x) (outer V y) ↔ SumMem U V (x - y + (x - y)) := by
  refine ⟨double_mem hU hV uz, ?_⟩
  intro hd g
  exact ⟨reverse_product z hU hV hd, reverse_product z hV hU (hd.swap_neg hU hV)⟩

/-- The subgroup generated by a single element, by the intersection definition. -/
def generated (z : A) (g w : A × Bool) : Prop :=
  ∀ L, Sub z L → L g → L w

def Cyclic (z : A) (H : A × Bool → Prop) : Prop :=
  ∃ g, H = generated z g

theorem generated_sub (z : A) (g : A × Bool) : Sub z (generated z g) where
  one := fun _ h _ => h.one
  mul_mem := fun ha hb L h hLg => h.mul_mem (ha L h hLg) (hb L h hLg)
  inv_mem := fun ha L h hLg => h.inv_mem (ha L h hLg)

theorem generated_self (z : A) (g : A × Bool) : generated z g g :=
  fun _ _ h => h

/-- The base part of every cyclic subgroup meeting the outside coset. -/
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z

theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) where
  zero := .inl rfl
  plus := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> unfold squareSpan <;> grind
  neg := by
    rintro a (rfl | rfl) <;> unfold squareSpan <;> grind

theorem generated_outer (hz : z + z = 0) (x : A) :
    generated z (x, true) = outer (squareSpan z) x := by
  have hZ := squareSpan_base hz
  have hG := generated_sub z (x, true)
  have hx := generated_self z (x, true)
  have hT : trace (generated z (x, true)) = squareSpan z := by
    funext a
    apply propext
    constructor
    · intro ha
      exact ha _ (outer_sub hZ (.inr rfl) x) (outer_self hZ x)
    · rintro (rfl | rfl)
      · exact hG.one
      · exact hG.square_mem hx
  exact (hG.outer_eq hx).trans (congrArg (fun U => outer U x) hT)

theorem generated_inner_no_outer (z a x : A) : ¬ generated z (a, false) (x, true) := by
  have hAll : Base (fun _ : A => True) := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  intro h
  exact h _ (inner_sub z hAll) trivial

/-- No generator from the base can produce an outside subgroup. -/
theorem outer_cyclic_iff (hz : z + z = 0) (hU : Base U) (x : A) :
    Cyclic z (outer U x) ↔ U = squareSpan z := by
  constructor
  · rintro ⟨⟨a, _ | _⟩, he⟩
    · have hx := outer_self hU x
      rw [he] at hx
      exact (generated_inner_no_outer z a x hx).elim
    · rw [generated_outer hz] at he
      exact ((outer_eq_iff hU x a).mp he).1
  · rintro rfl
    exact ⟨(x, true), (generated_outer hz x).symm⟩

theorem generated_outer_eq_iff (hz : z + z = 0) (x y : A) :
    generated z (x, true) = generated z (y, true) ↔ x - y = 0 ∨ x - y = z := by
  rw [generated_outer hz, generated_outer hz, outer_eq_iff (squareSpan_base hz)]
  exact and_iff_right rfl

theorem cyclic_outer_permutes_iff (hz : z + z = 0) (x y : A) :
    Permutes z (generated z (x, true)) (generated z (y, true)) ↔
      x - y + (x - y) = 0 ∨ x - y + (x - y) = z := by
  have hZ := squareSpan_base hz
  rw [generated_outer hz, generated_outer hz, outer_permutes_iff hZ hZ (.inr rfl)]
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    rw [← he]
    exact hZ.plus hu hv
  · intro h
    exact ⟨_, 0, h, hZ.zero, AddCommMonoid.add_zero _⟩

/-- Any presentation of the quotient B = A / ⟨z⟩ by a surjection with
the specified kernel. This allows a concrete coordinate model for B. -/
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a

namespace Projection

variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}

theorem map_zero : p.map 0 = 0 := (p.kernel 0).mpr (.inl rfl)
theorem map_z : p.map z = 0 := (p.kernel z).mpr (.inr rfl)

theorem map_neg (a : A) : p.map (-a) = -p.map a := by
  have h := p.plus (-a) a
  rw [AddCommGroup.neg_add_cancel, p.map_zero] at h
  grind

theorem map_minus (a a' : A) : p.map (a - a') = p.map a - p.map a' := by
  rw [AddCommGroup.sub_eq_add_neg, p.plus, p.map_neg, AddCommGroup.sub_eq_add_neg]

def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b

theorem pre_base (hS : Base S) : Base (p.pre S) where
  zero := by simp only [pre, p.map_zero, hS.zero]
  plus := by
    intro a b ha hb
    unfold pre
    rw [p.plus]
    exact hS.plus ha hb
  neg := by
    intro a ha
    unfold pre
    rw [p.map_neg]
    exact hS.neg ha

theorem pre_z (hS : Base S) : p.pre S z := by
  simp only [pre, p.map_z, hS.zero]

theorem image_base (hU : Base U) : Base (p.image U) where
  zero := ⟨0, hU.zero, p.map_zero⟩
  plus := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, hU.plus ha hb, p.plus a b⟩
  neg := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, hU.neg ha, p.map_neg a⟩

theorem pre_image (hU : Base U) (uz : U z) : p.pre (p.image U) = U := by
  funext a
  apply propext
  constructor
  · rintro ⟨b, hb, h⟩
    have hk : squareSpan z (a - b) := (p.kernel _).mp (by
      rw [p.map_minus, h, AddCommGroup.sub_self])
    have hu : U (a - b) := by
      rcases hk with h0 | hz
      · rw [h0]
        exact hU.zero
      · rw [hz]
        exact uz
    simpa only [AddCommGroup.sub_add_cancel] using hU.plus hu hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem image_pre (S : B → Prop) : p.image (p.pre S) = S := by
  funext b
  apply propext
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := p.surj b
    exact ⟨a, hb, rfl⟩

/-- A quotient subgroup S and a coset representative b determine an outside
subgroup of the original group. -/
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)

theorem label_map (S : B → Prop) (x : A) :
    p.label S (p.map x) = outer (p.pre S) x := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · simp only [label, outer, pre, p.map_minus]

theorem outside_iff (H : A × Bool → Prop) :
    (Sub z H ∧ ∃ a, H (a, true)) ↔ (∃ S b, Base S ∧ H = p.label S b) := by
  constructor
  · rintro ⟨hH, x, hx⟩
    refine ⟨p.image (trace H), p.map x, p.image_base hH.base, ?_⟩
    rw [p.label_map, p.pre_image hH.base (hH.square_mem hx)]
    exact hH.outer_eq hx
  · rintro ⟨S, b, hS, rfl⟩
    obtain ⟨x, rfl⟩ := p.surj b
    rw [p.label_map]
    exact ⟨outer_sub (p.pre_base hS) (p.pre_z hS) x, x, outer_self (p.pre_base hS) x⟩

theorem label_eq_iff (hS : Base S) (b c : B) :
    p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.label_map, p.label_map, outer_eq_iff (p.pre_base hS)]
  have h : p.pre S = p.pre T ↔ S = T := by
    constructor
    · intro he
      simpa only [p.image_pre] using congrArg p.image he
    · exact congrArg p.pre
  rw [h]
  simp only [pre, p.map_minus]

theorem sum_mem_iff (T : B → Prop) (a : A) :
    SumMem (p.pre S) (p.pre T) a ↔ SumMem S T (p.map a) := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨p.map x, p.map y, hx, hy, (p.plus x y).symm⟩
  · rintro ⟨b, c, hb, hc, he⟩
    obtain ⟨x, rfl⟩ := p.surj b
    refine ⟨x, a - x, hb, ?_, by grind⟩
    unfold pre
    rw [p.map_minus, ← he, show p.map x + c - p.map x = c by grind]
    exact hc

theorem label_permutes_iff (hS : Base S) (hT : Base T) (b c : B) :
    Permutes z (p.label S b) (p.label T c) ↔ SumMem S T (b - c + (b - c)) := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.label_map, p.label_map, outer_permutes_iff (p.pre_base hS) (p.pre_base hT) (p.pre_z hS),
    p.sum_mem_iff T, p.plus, p.map_minus]

def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b

theorem point_map (hz : z + z = 0) (x : A) :
    p.point (p.map x) = generated z (x, true) := by
  have he : p.pre (fun t => t = 0) = squareSpan z :=
    funext fun a => propext (p.kernel a)
  rw [point, p.label_map, generated_outer hz, he]

theorem point_eq_iff (b c : B) : p.point b = p.point c ↔ b = c := by
  have h0 : Base (fun t : B => t = 0) := by
    constructor
    · rfl
    · intro a b ha hb
      grind
    · intro a ha
      grind
  rw [point, point, p.label_eq_iff h0]
  simp only [true_and, AddCommGroup.sub_eq_zero_iff]

/-- Cyclic outside subgroups, exactly once each as b ranges over B. -/
theorem cyclic_outside_iff (hz : z + z = 0) (H : A × Bool → Prop) :
    (Cyclic z H ∧ ∃ x, H (x, true)) ↔ ∃ b, H = p.point b := by
  constructor
  · rintro ⟨⟨⟨a, _ | _⟩, rfl⟩, x, hx⟩
    · exact (generated_inner_no_outer z a x hx).elim
    · exact ⟨p.map a, (p.point_map hz a).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := p.surj b
    rw [p.point_map hz]
    exact ⟨⟨(x, true), rfl⟩, x, generated_self _ _⟩

theorem point_permutes_iff (hz : z + z = 0) (b c : B) :
    Permutes z (p.point b) (p.point c) ↔ b - c + (b - c) = 0 := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.point_map hz, p.point_map hz, cyclic_outer_permutes_iff hz, ← p.map_minus, ← p.plus,
    p.kernel]
  rfl

end Projection

/-! The projection hypothesis has a canonical witness for every allowed square. -/
namespace Base

theorem nat_mem (hU : Base U) (n : Nat) (hx : U x) : U (n • x) := by
  induction n with
  | zero => rw [NatModule.zero_nsmul]; exact hU.zero
  | succ n ih => rw [NatModule.add_one_nsmul]; exact hU.plus ih hx

theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by
  match n with
  | (k : Nat) =>
    rw [IntModule.zsmul_natCast_eq_nsmul]
    exact hU.nat_mem k hx
  | -(k + 1 : Nat) =>
    rw [IntModule.neg_zsmul, IntModule.zsmul_natCast_eq_nsmul]
    exact hU.neg (hU.nat_mem _ hx)

def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc

def Factor (hU : Base U) := Quotient hU.congruence

def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a

def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)

instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl

theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) :=
  ⟨Quotient.exact (s := hU.congruence), Quotient.sound (s := hU.congruence)⟩

end Base

def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]

namespace Base

theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) where
  zero := ⟨0, 0, hU.zero, hV.zero, AddCommMonoid.add_zero _⟩
  plus := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨x, y, hx, hy, rfl⟩
    exact ⟨a + x, b + y, hU.plus ha hx, hV.plus hb hy, by grind⟩
  neg := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨-a, -b, hU.neg ha, hV.neg hb, by grind⟩

theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a :=
  ⟨a, 0, ha, hV.zero, AddCommMonoid.add_zero _⟩

theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a :=
  ⟨0, a, hU.zero, ha, AddCommMonoid.zero_add _⟩

theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) :
    (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by
  constructor
  · intro h
    exact ⟨fun a ha => h _ (hV.left_in a ha), fun a ha => h _ (hU.right_in a ha)⟩
  · rintro ⟨hl, hr⟩ _ ⟨a, b, ha, hb, rfl⟩
    exact hD.plus (hl a ha) (hr b hb)

def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor :=
  Quotient.lift (s := hU.congruence) hV.coset
    (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))

theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) :
    hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r :=
  Quotient.inductionOn₂ q r (fun _ _ => rfl)

theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) :
    ∃ q, hU.project hV le q = t := Quotient.inductionOn t (fun a => ⟨hU.coset a, rfl⟩)

end Base

namespace Projection

variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}

/-- The parameter for a given S is genuinely an element of B/S. -/
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) :=
  Quotient.lift (s := hS.congruence) (p.label S)
    (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)

theorem extLabel_range (H : A × Bool → Prop) :
    (Sub z H ∧ ∃ a, H (a, true)) ↔
      ∃ S : B → Prop, ∃ hS : Base S, ∃ q : hS.Factor, H = p.extLabel hS q := by
  rw [p.outside_iff]
  constructor
  · rintro ⟨S, b, hS, rfl⟩
    exact ⟨S, hS, hS.coset b, rfl⟩
  · rintro ⟨S, hS, q, rfl⟩
    exact Quotient.inductionOn q (fun b => ⟨S, b, hS, rfl⟩)

theorem extLabel_base {hS : Base S} {hT : Base T} (q : hS.Factor) (r : hT.Factor) :
    p.extLabel hS q = p.extLabel hT r → S = T := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b he
  exact ((p.label_eq_iff hS a b).mp he).1

theorem extLabel_injective (hS : Base S) (q r : hS.Factor) :
    p.extLabel hS q = p.extLabel hS r ↔ q = r := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  change p.label S a = p.label S b ↔ hS.coset a = hS.coset b
  rw [p.label_eq_iff hS, hS.coset_eq_iff, and_iff_right rfl]

/-- The actual coset product test, using the two projections to B/(S+T). -/
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  let hD := hS.join hT
  change Permutes z (p.label S a) (p.label T b) ↔
    hD.coset (a - b + (a - b)) = hD.coset 0
  rw [p.label_permutes_iff hS hT, hD.coset_eq_iff, show a - b + (a - b) - 0 =
    a - b + (a - b) by grind]

end Projection

/-! Connection with the finite sums in Counts.lean.

A model presents the subgroup lattice by points (subgroup predicates) and
types. We require the supplied sizes and coset lists to be correct. The
index-two flags, quotient maps and pair statistic are derived below.
-/
namespace Lattice

open Dicyclic.Counts
open scoped Classical

variable {B T : Type} [IntModule B] [DecidableEq T]

abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor

noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0

theorem mono {X : Type} (d : Domain X) {f g : X → Nat} (le : ∀ x, f x ≤ g x) :
    d.sum f ≤ d.sum g := by
  unfold Domain.sum
  induction d.items with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (le a) ih

theorem eq_of_sum {X : Type} (d : Domain X) {f g : X → Nat} (le : ∀ x, f x ≤ g x)
    (he : d.sum f = d.sum g) (x : X) : f x = g x := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ y, f y + (if x = y then 1 else 0) ≤ g y := by
    intro y
    by_cases hy : x = y
    · subst y
      rw [ite_eq_left rfl]
      have := le x
      omega
    · simpa [hy] using le y
  have hs := mono d h
  rw [d.add, d.single x (fun _ => 1), he] at hs
  omega

/-- Translation identifies each coset with its kernel. -/
theorem fiber_card (d : Domain B) (s : Point B) (q : Space s) :
    d.sum (ind (fun a => s.property.coset a = q)) = d.sum (ind s.val) := by
  refine Quotient.inductionOn q ?_
  intro b
  rw [← d.translate (ind s.val) (-b)]
  apply d.congr
  intro a
  change ind (fun a => s.property.coset a = s.property.coset b) a = _
  simp only [ind, s.property.coset_eq_iff, AddCommGroup.sub_eq_add_neg]

theorem zero_iff (s : Point B) (a : B) :
    s.property.coset a = 0 ↔ s.val a := by
  change s.property.coset a = s.property.coset 0 ↔ _
  rw [s.property.coset_eq_iff, show a - 0 = a by grind]

def two (s : Point B) (q : Space s) (a : B) : Prop :=
  squareSpan q (s.property.coset a)

theorem two_card (d : Domain B) (s : Point B) (q : Space s) (hq : q ≠ 0) :
    d.sum (ind (two s q)) = 2 * d.sum (ind s.val) := by
  rw [Nat.two_mul]
  refine Eq.trans ?_ ((congrArg (· + _) (fiber_card d s 0)).trans (congrArg (_ + ·) (fiber_card d s q)))
  rw [← d.add]
  apply d.congr
  intro a
  simp only [ind, two, squareSpan]
  by_cases h : s.property.coset a = q
  · simp [h, hq]
  · by_cases h0 : s.property.coset a = 0 <;> simp [h0, h, Ne.symm hq]

theorem two_base (s : Point B) (q : Space s) (hq : q + q = 0) : Base (two s q) where
  zero := (squareSpan_base hq).zero
  plus := fun ha hb => (squareSpan_base hq).plus ha hb
  neg := fun ha => (squareSpan_base hq).neg ha

/-- A finite presentation of the subgroup types with actual ambient members
and coset spaces. These hypotheses are solely single-subgroup data. -/
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s

def related (s : Point B) (q : Space s) (t : Point B) : Prop :=
  Model.invElt q ∧ t.val = two s q

theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) :
    ∃ t, ∀ f, related s q f ↔ t = f := by
  refine ⟨⟨two s q, two_base s q hq.1⟩, ?_⟩
  intro f
  constructor
  · intro h
    exact Subtype.ext h.2.symm
  · rintro rfl
    exact ⟨hq, rfl⟩

namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D

theorem order_pos (s : Point B) : 0 < M.order (M.tag s) := by
  rw [D.order]
  have hs : ∀ a : B, (if (0 : B) = a then 1 else 0) ≤ ind s.val a := by
    intro a
    by_cases h : (0 : B) = a
    · subst a
      simp [ind, s.property.zero]
    · simp [h]
  have h := mono D.carrier hs
  rw [D.carrier.single 0 (fun _ => 1)] at h
  exact h

theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) :
    Model.invElt q ∧ M.covers s t := by
  refine ⟨h.1, (D.below _ _).mpr ?_, ?_⟩
  · intro a ha
    rw [h.2]
    exact .inl ((zero_iff s a).mpr ha)
  · rw [D.order, D.order, h.2, two_card D.carrier s q h.1.2]

theorem new_element (s t : Point B) (ht : M.covers s t) :
    ∃ a, t.val a ∧ ¬s.val a := by
  apply Classical.byContradiction
  intro h
  have e : s = t := by
    apply Subtype.ext
    funext a
    exact propext ⟨(D.below s t).mp ht.1 a, fun ha => Classical.byContradiction
      (fun hna => h ⟨a, ha, hna⟩)⟩
  have hh := ht.2
  rw [← e] at hh
  have hpos := D.order_pos s
  omega

theorem covered_eq (s t : Point B) (ht : M.covers s t) (a : B) (ha : t.val a)
    (na : ¬s.val a) : t.val = two s (s.property.coset a) := by
  have hq : s.property.coset a ≠ 0 := fun h => na ((zero_iff s a).mp h)
  have hin : ∀ b, two s (s.property.coset a) b → t.val b := by
    rintro b (h | h)
    · exact (D.below s t).mp ht.1 _ ((zero_iff s b).mp h)
    · have hsub := (D.below s t).mp ht.1 _ ((s.property.coset_eq_iff _ _).mp h)
      simpa only [AddCommGroup.sub_add_cancel] using t.property.plus hsub ha
  have hle : ∀ b, ind (two s (s.property.coset a)) b ≤ ind t.val b := by
    intro b
    by_cases h : two s (s.property.coset a) b
    · simp [ind, h, hin b h]
    · simp [ind, h]
  have he := ht.2
  rw [D.order, D.order, ← two_card D.carrier s _ hq] at he
  funext b
  apply propext
  refine ⟨?_, hin b⟩
  intro hb
  have h := eq_of_sum D.carrier hle he.symm b
  by_cases hh : two s (s.property.coset a) b
  · exact hh
  · simp [ind, hh, hb] at h

theorem down (s t : Point B) (ht : M.covers s t) :
    ∃ q, ∀ r, related s r t ↔ q = r := by
  obtain ⟨a, ha, na⟩ := D.new_element s t ht
  have hq : s.property.coset a ≠ 0 := fun h => na ((zero_iff s a).mp h)
  have he := D.covered_eq s t ht a ha na
  have hsum : s.property.coset a + s.property.coset a = 0 := by
    have h := t.property.plus ha ha
    rw [he] at h
    change s.property.coset a + s.property.coset a = 0 ∨
      s.property.coset a + s.property.coset a = s.property.coset a at h
    grind
  refine ⟨s.property.coset a, ?_⟩
  intro r
  constructor
  · intro h
    rw [h.2] at ha
    exact Or.resolve_left ha hq
  · rintro rfl
    exact ⟨⟨hsum, hq⟩, he⟩

noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down

theorem join_eq (s t : Point B) :
    (M.join s t).val = SumMem s.val t.val := by
  let d : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
  have hd : M.below (M.join s t) d = true := (M.join_le s t d).mpr
    ⟨(D.below _ _).mpr t.property.left_in, (D.below _ _).mpr s.property.right_in⟩
  have h := (M.join_le s t _).mp (M.refl _)
  have h' := (s.property.join_le_iff t.property (M.join s t).property).mpr
    ⟨(D.below _ _).mp h.1, (D.below _ _).mp h.2⟩
  exact funext fun a => propext ⟨(D.below _ _).mp hd a, h' a⟩

variable (p : Projection z B)

/-- The summand in the abstract lattice calculation equals the permutation
indicator for two concrete subgroups of the inversion extension. -/
theorem good_pair (s t : Point B) (q : Space s) (r : Space t) :
    let h := (M.join_le s t _).mp (M.refl _)
    Model.doubleZero (D.quotients.project s (M.join s t) h.1 q -
      D.quotients.project t (M.join s t) h.2 r) =
    if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0 := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  let j := M.join s t
  change (if j.property.coset (a - b + (a - b)) = 0 then 1 else 0) =
    if Permutes z (p.label s.val a) (p.label t.val b) then 1 else 0
  simp only [zero_iff, j, D.join_eq, p.label_permutes_iff s.property t.property]

theorem good (s t : Point B) :
    D.quotients.good s t =
    (D.spaces s).sum (fun q => (D.spaces t).sum (fun r =>
      if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0)) := by
  apply (D.spaces s).congr
  intro q
  apply (D.spaces t).congr
  intro r
  exact D.good_pair p s t q r

theorem external_sum :
    M.points.sum (fun s => M.points.sum (fun t =>
      (D.spaces s).sum (fun q => (D.spaces t).sum (fun r =>
        if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0)))) =
    M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  refine Eq.trans ?_ D.quotients.success
  apply M.points.congr
  intro s
  apply M.points.congr
  intro t
  exact (D.good p s t).symm

end Presentation

abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat

/-- Evaluate an indicator on an actual pair of subgroups. -/
noncomputable def indicator (z : A) (H K : A × Bool → Prop) :=
  if Permutes z H K then 1 else 0

noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))

def combined (I O : Family A) : Family A := fun f => I f + O f

/-- Choose all subgroups of A, or just the cyclic ones. -/
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A :=
  fun f => I.sum fun u => f (inner u.val.val)

structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n

variable {select : Point A → Prop} (I : Domain {s : Point A // select s})

/-- With an inner and outer enumeration, the denominator is the square of
this total, and the next lemma computes the full ordered numerator. -/
theorem total_count {O : Family A} {e : Nat} (h : Linear O e) :
    combined (inside I) O (fun _ => 1) = I.card + e := by
  rw [combined, h.const, Nat.mul_one]
  rfl

theorem pair_count (z : A) {O : Family A} {e : Nat} (h : Linear O e) :
    pairs z (combined (inside I) O) = I.card^2 + 2 * I.card * e + pairs z O := by
  have hl (u : {s : Point A // select s}) :
      indicator z (inner u.val.val) = fun _ => 1 := by
    funext K
    simp [indicator, inner_permutes z u.val.property K]
  have hr (K : A × Bool → Prop) : inside I (indicator z K) = I.card := by
    apply I.congr
    intro u
    simp [indicator, (inner_permutes z u.val.property K).symm]
  change I.sum (fun u => inside I (indicator z (inner u.val.val)) +
    O (indicator z (inner u.val.val))) +
    O (fun K => inside I (indicator z K) + O (indicator z K)) = _
  simp only [hr, hl, h.const, I.const, Nat.mul_one]
  rw [h.plus (fun _ => I.card) (fun K => O (indicator z K)), h.const]
  unfold pairs
  rw [show inside I (fun _ => 1) = I.card by rfl]
  grind

variable (p : Projection z B)

def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))

theorem cyclic_linear (L : Domain B) : Linear (cyclicExt p L) L.card :=
  ⟨fun _ _ => L.add _ _, fun n => L.const n⟩

theorem cyclic_sum (hz : z + z = 0) (L : Domain B) :
    pairs z (cyclicExt p L) = L.card * L.sum Model.doubleZero := by
  unfold pairs cyclicExt
  rw [L.swap, ← L.const]
  apply L.congr
  intro c
  refine Eq.trans ?_ (L.translate Model.doubleZero (-c))
  apply L.congr
  intro b
  simp only [indicator, p.point_permutes_iff hz, Model.doubleZero, AddCommGroup.sub_eq_add_neg]

/-- The inner selection for the cyclic count is intrinsic to the ambient group. -/
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}

theorem cyclic_count (hz : z + z = 0) (J : Domain (CyclicPoint z)) (L : Domain B) :
    let F := combined (inside J) (cyclicExt p L)
    F (fun _ => 1) = J.card + L.card ∧
    pairs z F = J.card^2 + 2 * J.card * L.card + L.card * L.sum Model.doubleZero := by
  exact ⟨total_count J (cyclic_linear p L), by
    rw [pair_count J z (cyclic_linear p L), cyclic_sum p hz]⟩

namespace Presentation

variable {M : Model (Point B) T} (D : Presentation M)

def outside : Family A := fun f => M.points.sum fun s =>
  (D.spaces s).sum fun q => f (p.extLabel s.property q)

def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t

theorem outside_linear : Linear (D.outside p) (E M) where
  plus := by
    intro f g
    unfold outside
    rw [← M.points.add]
    apply M.points.congr
    intro s
    exact (D.spaces s).add _ _
  const := by
    intro n
    unfold E outside
    rw [← M.external_count, ← M.points.mulRight]
    apply M.points.congr
    intro s
    rw [(D.spaces s).const, D.index]

theorem outside_pairs :
    pairs z (D.outside p) =
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  refine Eq.trans ?_ (D.external_sum p)
  apply M.points.congr
  intro s
  exact (D.spaces s).swap M.points
    (fun q t => (D.spaces t).sum fun r => indicator z (p.extLabel s.property q) (p.extLabel t.property r))

theorem all_count (J : Domain {_s : Point A // True}) :
    let F := combined (inside J) (D.outside p)
    F (fun _ => 1) = J.card + E M ∧
    pairs z F = J.card^2 + 2 * J.card * E M +
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  exact ⟨total_count J (D.outside_linear p), by
    rw [pair_count J z (D.outside_linear p), D.outside_pairs p]⟩

end Presentation

/-- The cyclic inner selection agrees with cyclicity in A itself. -/
def span (a t : A) : Prop := ∀ U, Base U → U a → U t

theorem inner_generated (z a : A) :
    generated z (a, false) = inner (span a) := by
  funext g
  apply propext
  rcases g with ⟨b, _ | _⟩
  · constructor
    · intro h U hU ha
      exact h _ (inner_sub z hU) ha
    · intro h L hL ha
      exact h (trace L) hL.base ha
  · exact iff_false_intro (generated_inner_no_outer z a b)

omit [IntModule A] in
theorem inner_eq_iff : inner U = inner V ↔ U = V :=
  ⟨fun h => funext fun a => congrFun h (a, false), congrArg inner⟩

theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by
  constructor
  · rintro ⟨⟨a, _ | _⟩, h⟩
    · rw [inner_generated, inner_eq_iff] at h
      exact ⟨a, h⟩
    · have hx := generated_self z (a, true)
      rw [← h] at hx
      exact hx.elim
  · rintro ⟨a, rfl⟩
    exact ⟨(a, false), (inner_generated z a).symm⟩

/-- The very labels used in the two nested enumerations. -/
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] :=
  Sum {_s : Point A // True} (Sigma (Space (B := B)))

abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B

def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q

def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b

theorem distinct_ext (U : A → Prop) (s : Point B) (q : Space s) :
    inner U ≠ p.extLabel s.property q := by
  intro h
  obtain ⟨_, a, ha⟩ := (p.extLabel_range (inner U)).mpr ⟨s.val, s.property, q, h⟩
  exact ha

theorem distinct_point (hz : z + z = 0) (U : A → Prop) (b : B) :
    inner U ≠ p.point b := by
  intro h
  obtain ⟨_, a, ha⟩ := (p.cyclic_outside_iff hz (inner U)).mpr ⟨b, h⟩
  exact ha

theorem all_injective (a b : AllLabels A B) : allGroup p a = allGroup p b → a = b := by
  rcases a with u | ⟨s, q⟩ <;> rcases b with v | ⟨t, r⟩ <;> intro h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (inner_eq_iff.mp h)))
  · exact (distinct_ext p _ t r h).elim
  · exact (distinct_ext p _ s q h.symm).elim
  · have he : s = t := Subtype.ext (p.extLabel_base q r h)
    subst t
    have eq := (p.extLabel_injective s.property q r).mp h
    rw [eq]

theorem cyclic_injective (hz : z + z = 0) (a b : CyclicLabels z B) :
    cyclicGroup p a = cyclicGroup p b → a = b := by
  rcases a with u | x <;> rcases b with v | y <;> intro h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (inner_eq_iff.mp h)))
  · exact (distinct_point p hz _ y h).elim
  · exact (distinct_point p hz _ x h.symm).elim
  · exact congrArg Sum.inr ((p.point_eq_iff x y).mp h)

theorem all_range (H : A × Bool → Prop) : Sub z H ↔ ∃ a, H = allGroup p a := by
  constructor
  · intro h
    by_cases ho : ∃ a, H (a, true)
    · obtain ⟨S, hS, q, he⟩ := (p.extLabel_range H).mp ⟨h, ho⟩
      exact ⟨.inr ⟨⟨S, hS⟩, q⟩, he⟩
    · exact ⟨.inl ⟨⟨trace H, h.base⟩, trivial⟩, Sub.inner_eq (fun a ha => ho ⟨a, ha⟩)⟩
  · rintro ⟨u | ⟨s, q⟩, rfl⟩
    · exact inner_sub z u.val.property
    · exact ((p.extLabel_range _).mpr ⟨s.val, s.property, q, rfl⟩).1

theorem cyclic_range (hz : z + z = 0) (H : A × Bool → Prop) :
    Cyclic z H ↔ ∃ a, H = cyclicGroup p a := by
  constructor
  · intro h
    by_cases ho : ∃ a, H (a, true)
    · obtain ⟨b, he⟩ := (p.cyclic_outside_iff hz H).mp ⟨h, ho⟩
      exact ⟨.inr b, he⟩
    · have hsub : Sub z H := by
        obtain ⟨g, rfl⟩ := h
        exact generated_sub z g
      have he : H = inner (trace H) := Sub.inner_eq (fun a ha => ho ⟨a, ha⟩)
      exact ⟨.inl ⟨⟨trace H, hsub.base⟩, he ▸ h⟩, he⟩
  · rintro ⟨u | b, rfl⟩
    · exact u.property
    · exact ((p.cyclic_outside_iff hz _).mpr ⟨b, rfl⟩).1

end Lattice
end Dicyclic.Inversion

end
section -- Flags

/-! Binary flags for a subgroup of a group of exponent four.
All constructions use ordinary additive groups and actual subgroup predicates.
The flag U=2H ≤ V=H[2] records the possible doubles and the kernel of doubling. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]

def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x

variable {H K U V T : A → Prop}

theorem wbase : Base (@W A _) where
  zero := by unfold W; grind
  plus := by unfold W; grind
  neg := by unfold W; grind

theorem meet_base (u : Base U) (v : Base V) : Base (meet U V) where
  zero := ⟨u.zero,v.zero⟩
  plus := fun h k => ⟨u.plus h.1 k.1,v.plus h.2 k.2⟩
  neg := fun h => ⟨u.neg h.1,v.neg h.2⟩

theorem soc_base (b : Base H) : Base (soc H) := meet_base b wbase

theorem dbl_base (b : Base H) : Base (dbl H) where
  zero := ⟨0,b.zero,by grind⟩
  plus := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,b.plus hx hy,by grind⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,b.neg hx,by grind⟩

theorem flag (four : ∀ x : A, W (x+x)) (b : Base H) (x : A) (hx : dbl H x) :
    soc H x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨b.plus hy hy,four y⟩

noncomputable def liftOf (H : A → Prop) (x : A) : A :=
  if h : dbl H x then Classical.choose h else 0

theorem lift_spec {x : A} (h : dbl H x) :
    H (liftOf H x) ∧ liftOf H x + liftOf H x = x := by
  simp only [liftOf, dite_eq_left h]
  exact Classical.choose_spec h

theorem fiber (b : Base H) {x y : A} (h : dbl H x) :
    H y ∧ y+y=x ↔ soc H (y - liftOf H x) := by
  obtain ⟨h1,h2⟩ := lift_spec h
  constructor
  · intro hy
    refine ⟨b.minus hy.1 h1, ?_⟩
    unfold W
    grind
  · rintro ⟨hy,e⟩
    have := b.plus hy h1
    unfold W at e
    rw [show y-liftOf H x+liftOf H x=y by grind] at this
    exact ⟨this,by grind⟩

theorem plus_defect (b : Base H) {x y : A} (hx : dbl H x) (hy : dbl H y) :
    soc H (liftOf H x + liftOf H y - liftOf H (x+y)) := by
  obtain ⟨h1,h2⟩ := lift_spec hx
  obtain ⟨h3,h4⟩ := lift_spec hy
  exact (fiber b ((dbl_base b).plus hx hy)).mp ⟨b.plus h1 h3,by grind⟩

def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x

theorem diff_mem {x : A} (hx : common H K x) : W (diff H K x) := by
  have a := (lift_spec hx.1).2
  have b := (lift_spec hx.2).2
  unfold diff W
  grind

theorem diff_add (h : Base H) (k : Base K) {x y : A}
    (hx : common H K x) (hy : common H K y) :
    kernelSum H K (diff H K x + diff H K y - diff H K (x+y)) := by
  refine ⟨_,_,plus_defect h hx.1 hy.1,
    (soc_base k).neg (plus_defect k hx.2 hy.2), ?_⟩
  unfold diff
  grind

/-- The extra part of the sum in the two-torsion space is exactly
the image of the difference of the two sections, modulo V+V'. -/
theorem sum_image (h : Base H) (k : Base K) (z : A) :
    soc (SumMem H K) z ↔ ∃ x, common H K x ∧ kernelSum H K (z - diff H K x) := by
  constructor
  · rintro ⟨⟨a,b,ha,hb,rfl⟩,eq⟩
    unfold W at eq
    have x : dbl H (a+a) := ⟨a,ha,rfl⟩
    have y : dbl K (a+a) := ⟨-b,k.neg hb,by grind⟩
    refine ⟨_,⟨x,y⟩,_,_,(fiber h x).mp ⟨ha,rfl⟩,
      (soc_base k).neg ((fiber k y).mp ⟨k.neg hb,by grind⟩),?_⟩
    unfold diff
    grind
  · rintro ⟨x,hx,a,b,⟨ha,wa⟩,⟨hb,wb⟩,eq⟩
    have w := diff_mem hx
    refine ⟨⟨_,_,h.plus ha (lift_spec hx.1).1,k.minus hb (lift_spec hx.2).1,?_⟩,?_⟩
    · unfold diff at eq
      grind
    · rw [show z = a + b + diff H K x by grind]
      exact wbase.plus (wbase.plus wa wb) w

/-- A partially defined map on an elementary abelian subgroup. -/
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y

theorem linear_extension (d : Domain A) {S : A → Prop} (s : Base S)
    (u : Base U) (sub : ∀ x, S x → U x) (wu : ∀ x, U x → W x)
    (R : A → A → Prop)
    (add : ∀ {x y a b}, U x → U y → R x a → R y b → R (x+y) (a+b))
    (sur : ∀ x, U x → ∃ a, W a ∧ R x a)
    (f : A → A) (lf : LinearOn S f) (rf : ∀ x, S x → R x (f x)) :
    ∃ g, LinearOn U g ∧ (∀ x, U x → R x (g x)) ∧ ∀ x, S x → g x = f x := by
  have step (xs : List A) :
      ∃ (T : A → Prop) (g : A → A), Base T ∧ (∀ x, T x → U x) ∧
        LinearOn T g ∧ (∀ x, T x → R x (g x)) ∧ (∀ x, S x → T x ∧ g x = f x) ∧
        ∀ x, x ∈ xs → U x → T x := by
    induction xs with
    | nil => exact ⟨S,f,s,sub,lf,rf,fun _ h => ⟨h,rfl⟩,by simp⟩
    | cons z xs ih =>
      obtain ⟨T,g,t,tu,lg,rg,old,all⟩ := ih
      by_cases h : U z ∧ ¬ T z
      · obtain ⟨a,wa,ra⟩ := sur z h.1
        let P (x : A) := T x ∨ T (x-z)
        let k (x : A) := if T x then g x else g (x-z) + a
        have wz := wu z h.1
        unfold W at wz wa
        have alt {x : A} (hx : T (x-z)) : ¬ T x := by
          intro e
          have := t.minus e hx
          rw [show x - (x-z) = z by grind] at this
          exact h.2 this
        have pb : Base P := by
          refine ⟨.inl t.zero,?_,?_⟩
          · rintro x y (x1|x2) (y1|y2)
            · exact .inl (t.plus x1 y1)
            · exact .inr (by rw [show x+y-z=x+(y-z) by grind]; exact t.plus x1 y2)
            · exact .inr (by rw [show x+y-z=x-z+y by grind]; exact t.plus x2 y1)
            · exact .inl (by rw [show x+y=x-z+(y-z) by grind]; exact t.plus x2 y2)
          · rintro x (hx|hx)
            · exact .inl (t.neg hx)
            · exact .inr (by rw [show -x-z= -(x-z) by grind]; exact t.neg hx)
        have id1 {x : A} (hx : T x) : k x = g x := ite_eq_left hx
        have id2 {x : A} (hx : T x) : k (x+z) = g x + a := by
          have e : x+z-z=x := by grind
          unfold k
          rw [ite_eq_right (alt (e.symm ▸ hx)), e]
        refine ⟨P,k,pb,?_,⟨?_,?_⟩,?_,?_,?_⟩
        · rintro x (hx|hx)
          · exact tu x hx
          · simpa only [show x-z+z=x by grind] using u.plus (tu _ hx) h.1
        · rintro x (hx|hx)
          · rw [id1 hx]; exact lg.target hx
          · simp only [k, ite_eq_right (alt hx)]
            exact wbase.plus (lg.target hx) wa
        · rintro x y (hx|hx) (hy|hy)
          · rw [id1 (t.plus hx hy),id1 hx,id1 hy,lg.plus hx hy]
          · have aux := id2 (t.plus hx hy)
            rw [show x+(y-z)+z=x+y by grind,lg.plus hx hy] at aux
            rw [aux,id1 hx,show k y=g (y-z)+a from ite_eq_right (alt hy)]
            grind
          · have aux := id2 (t.plus hx hy)
            rw [show x-z+y+z=x+y by grind,lg.plus hx hy] at aux
            rw [aux,id1 hy,show k x=g (x-z)+a from ite_eq_right (alt hx)]
            grind
          · have aux := id1 (t.plus hx hy)
            rw [lg.plus hx hy,show x-z+(y-z)=x+y by grind] at aux
            rw [aux,show k x=g (x-z)+a from ite_eq_right (alt hx),
              show k y=g (y-z)+a from ite_eq_right (alt hy)]
            grind
        · rintro x (hx|hx)
          · rw [id1 hx]; exact rg _ hx
          · rw [show k x=g (x-z)+a from ite_eq_right (alt hx)]
            simpa only [show x-z+z=x by grind] using add (tu _ hx) h.1 (rg _ hx) ra
        · intro x hx
          exact ⟨.inl (old x hx).1,(id1 (old x hx).1).trans (old x hx).2⟩
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|he
          · exact .inr (by rw [show x-x=0 by grind]; exact t.zero)
          · exact .inl (all x he hu)
      · refine ⟨T,g,t,tu,lg,rg,old,?_⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|he
        · exact Classical.byContradiction (fun e => h ⟨hu,e⟩)
        · exact all x he hu
  obtain ⟨T,g,_,tu,lg,rg,old,all⟩ := step d.items
  have e : T=U := funext fun x => propext ⟨tu x,all x (d.complete x)⟩
  subst T
  exact ⟨g,lg,rg,fun x hx => (old x hx).2⟩

/-- A representative of a linear map with values in W/T. -/
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))

theorem diff_linear (h : Base H) (k : Base K) :
    ModMap (common H K) (kernelSum H K) (diff H K) :=
  ⟨diff_mem, diff_add h k⟩

theorem lift_and_extend (d : Domain A) (u : Base U) (t : Base T)
    (wu : ∀ x, U x → W x) {p : A → A} (hp : ModMap U T p) :
    ∃ g, LinearOn W g ∧ ∀ x, U x → T (g x - p x) := by
  let S (x : A) := x = 0
  have s : Base S := ⟨rfl,by unfold S; grind,by unfold S; grind⟩
  have f : LinearOn S (fun _ : A => 0) := ⟨fun _ => wbase.zero, by intros; grind⟩
  have e : T (0 - p 0) := by
    have a := t.neg (hp.add u.zero u.zero)
    rw [show (0:A)+0=0 by grind] at a
    rwa [show 0-p 0= -(p 0 + p 0-p 0) by grind]
  have add : ∀ {x y a b : A}, U x → U y → T (a-p x) → T (b-p y) →
      T (a+b-p (x+y)) := by
    intro x y a b hx hy ha hb
    rw [show a+b-p (x+y)=(a-p x)+(b-p y)+(p x+p y-p (x+y)) by grind]
    exact t.plus (t.plus ha hb) (hp.add hx hy)
  obtain ⟨g,lg,rg,_⟩ := linear_extension d s u (by rintro _ rfl; exact u.zero) wu
    (fun x a => T (a-p x)) add
    (fun x hx => ⟨p x,hp.mem hx,by rw [show p x-p x=0 by grind];exact t.zero⟩)
    _ f (by rintro _ rfl;exact e)
  obtain ⟨k,lk,_,eq⟩ := linear_extension d u wbase wu (fun _ h => h)
    (fun _ _ => True) (by intros; trivial) (fun _ _ => ⟨0,wbase.zero,trivial⟩)
    _ lg (fun _ _ => trivial)
  exact ⟨k,lk,fun x hx => by rw [eq x hx];exact rg x hx⟩

def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)

variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)

include four l in
theorem twist_double (x : A) : twist f x + twist f x = x+x := by
  have e := l.target (four x)
  unfold W at e
  unfold twist
  grind

include four l in
theorem involution (x : A) : twist f (twist f x) = x := by
  have e := l.target (four x)
  unfold W at e
  rw [twist,twist_double four l,twist]
  grind

include four l in
theorem twist_plus (x y : A) : twist f (x+y) = twist f x + twist f y := by
  unfold twist
  rw [show x+y+(x+y)=x+x+(y+y) by grind,l.plus (four x) (four y)]
  grind

include l in
theorem twist_fix (x : A) (hx : W x) : twist f x = x := by
  have h := l.plus wbase.zero wbase.zero
  rw [show (0:A)+0=0 by grind] at h
  rw [twist,hx]
  grind

include four l in
theorem move_base (h : Base H) : Base (move f H) where
  zero := by unfold move; rw [twist_fix l _ wbase.zero];exact h.zero
  plus := by
    intro a b ha hb
    unfold move
    rw [twist_plus four l]
    exact h.plus ha hb
  neg := by
    intro a ha
    have e := twist_plus four l a (-a)
    rw [show a + -a = 0 by grind,twist_fix l _ wbase.zero] at e
    unfold move
    rw [show twist f (-a) = -twist f a by grind]
    exact h.neg ha

include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,twist_double four l y⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨twist f y,by unfold move;rw [involution four l]; exact hy,twist_double four l y⟩

include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by
  funext x
  by_cases e : W x
  · simp only [soc,move,twist_fix l x e]
  · simp [soc,e]

/-- Actual subgroups with a specified flag. -/
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }

def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V :=
  ⟨move f H.val,move_base four l H.property.1,
   (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩

include four l in
theorem shift_twice (H : Fiber U V) : shift four l (shift four l H) = H := by
  apply Subtype.ext
  funext x
  exact congrArg H.val (involution four l x)

include four l in
theorem section_change (H : Fiber U V) {x : A} (hx : U x) :
    V (liftOf (shift four l H).val x - liftOf H.val x - f x) := by
  have hx₁ : dbl H.val x := H.property.2.1.symm ▸ hx
  have hx₂ : dbl (shift four l H).val x := (shift four l H).property.2.1.symm ▸ hx
  obtain ⟨hy,ey⟩ := lift_spec hx₁
  have eq : twist f (liftOf H.val x) = liftOf H.val x + f x := by rw [twist,ey]
  have hy₂ : (shift four l H).val (twist f (liftOf H.val x)) := by
    change H.val (twist f (twist f _))
    rw [involution four l]
    exact hy
  have aux := (soc_base (shift four l H).property.1).neg
    ((fiber (shift four l H).property.1 hx₂).mp
      ⟨hy₂,(twist_double four l _).trans ey⟩)
  rw [(shift four l H).property.2.2,eq] at aux
  rwa [show liftOf (shift four l H).val x - liftOf H.val x - f x =
    -(liftOf H.val x + f x - liftOf (shift four l H).val x) by grind]

variable {U' V' : A → Prop}

def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop :=
  ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)

noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) :=
  hs.sum (fun H => if realizes K p H then 1 else 0)

theorem sub_map {p q : A → A} (t : Base T)
    (m : ModMap U T p) (n : ModMap U T q) : ModMap U T (fun x => q x - p x) where
  mem := fun hx => wbase.minus (n.mem hx) (m.mem hx)
  add := by
    intro x y hx hy
    rw [show q x-p x+(q y-p y)-(q (x+y)-p (x+y))=
         (q x+q y-q (x+y))-(p x+p y-p (x+y)) by grind]
    exact t.minus (n.add hx hy) (m.add hx hy)

/- Conditional uniformity, tested against any two maps to W/(V+V').
Every linear map is given by its representatives, with no assumption that
those representatives themselves are additive. -/
include four in
theorem uniform_difference (d : Domain A) (hs : Domain (Fiber U V))
    (H₀ : Fiber U V) (K : Fiber U' V') {p q : A → A}
    (m : ModMap (meet U U') (SumMem V V') p)
    (n : ModMap (meet U U') (SumMem V V') q) :
    frequency hs K p = frequency hs K q := by
  have u : Base U := H₀.property.2.1 ▸ dbl_base H₀.property.1
  have v : Base V := H₀.property.2.2 ▸ soc_base H₀.property.1
  have u' : Base U' := K.property.2.1 ▸ dbl_base K.property.1
  have v' : Base V' := K.property.2.2 ▸ soc_base K.property.1
  have j := meet_base u u'
  have t := v.join v'
  have wj : ∀ x, meet U U' x → W x := by
    intro x hx
    have he := hx.1
    rw [← H₀.property.2.1] at he
    exact (flag four H₀.property.1 x he).2
  obtain ⟨f,lf,ef⟩ := lift_and_extend d j t wj (sub_map t m n)
  unfold frequency
  rw [← hs.reindex (shift four lf) (shift four lf) (shift_twice four lf)
    (shift_twice four lf) (fun H => if realizes K q H then 1 else 0)]
  apply hs.congr
  intro H
  have he : realizes K p H ↔ realizes K q (shift four lf H) := by
    have delta (x : A) (hx : meet U U' x) :
        SumMem V V' ((diff (shift four lf H).val K.val x-q x) -
          (diff H.val K.val x-p x)) := by
      have e := t.plus (v'.left_in _ (section_change four lf H hx.1)) (ef x hx)
      unfold diff
      rwa [show liftOf (shift four lf H).val x - liftOf K.val x - q x -
        (liftOf H.val x - liftOf K.val x - p x) =
        liftOf (shift four lf H).val x - liftOf H.val x - f x + (f x - (q x - p x)) by grind]
    constructor
    · intro h x hx
      have aux := t.plus (delta x hx) (h x hx)
      rwa [show diff (shift four lf H).val K.val x - q x =
        ((diff (shift four lf H).val K.val x - q x) - (diff H.val K.val x - p x))
          + (diff H.val K.val x - p x) by grind]
    · intro h x hx
      have aux := t.minus (h x hx) (delta x hx)
      rwa [show diff H.val K.val x - p x = (diff (shift four lf H).val K.val x - q x) -
        ((diff (shift four lf H).val K.val x - q x) - (diff H.val K.val x - p x)) by grind]
  simp only [he]

end Dicyclic.Flags

end
section -- GroupTypes

/-!
Finite realization of the abelian subgroup types. The only enumeration supplied
to the construction is a list of the elements of the ambient abelian group.
-/

namespace Dicyclic.Types

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical

variable {X Y : Type}

theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨r, hr, hm⟩ := ih
    by_cases h : a ∈ r
    · refine ⟨r, hr, ?_⟩
      intro x
      rw [List.mem_cons, ← hm]
      exact ⟨Or.inr, fun hx => hx.elim (fun e => e.symm ▸ h) id⟩
    · refine ⟨a :: r, List.nodup_cons.mpr ⟨h, hr⟩, ?_⟩
      intro x
      rw [List.mem_cons, List.mem_cons, hm]

noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X :=
  ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1,
    fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩

noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)

noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)

def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)

theorem masks_cover (p : X → Prop) (l : List X) :
    ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by
  induction l with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons a l ih =>
    obtain ⟨q, hq, he⟩ := ih
    by_cases h : p a
    · refine ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
      intro x
      simp only [he, List.mem_cons]
      grind -abstractProof
    · refine ⟨q, List.mem_append.mpr (.inl hq), ?_⟩
      intro x
      rw [he, List.mem_cons]
      grind -abstractProof

noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])

noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) :=
  ontoDomain d (Quotient.mk s) Quotient.exists_rep

theorem positive (d : Domain X) (x : X) : 0 < d.card := by
  have h := mono (f := fun y => if x = y then 1 else 0) (g := fun _ => 1) d
    (by intro y; split <;> omega)
  rw [d.single x (fun _ => 1)] at h
  exact h

theorem cardinal_eq (d e : Domain X) : d.card = e.card := by
  have h := matching d e (fun _ => True) (fun _ => True) (fun x y => x = y)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun x _ => ⟨x, fun _ => Iff.rfl⟩)
    (fun y _ => ⟨y, fun _ => eq_comm⟩)
  simpa only [ite_true, Domain.card] using h

theorem uniform_divides [IntModule X] [IntModule Y] (d : Domain X) (e : Domain Y)
    (f : X → Y) (hp : ∀ x y, f (x + y) = f x + f y) (hs : Function.Surjective f) :
    e.card ∣ d.card := by
  have h := d.uniform e f hp hs (fun y => if (0 : Y) = y then 1 else 0)
  rw [e.single 0 (fun _ => 1), Nat.mul_one, Nat.mul_comm] at h
  exact ⟨_, h.symm⟩

variable {B : Type} [IntModule B] {s t u : Point B}

/-- Additive maps on subgroups. Values on the complement are ignored. -/
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b

structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a

namespace Hom

def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩

def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]

theorem zero (f : Hom s t) : f.map 0 = 0 := by
  have h := f.plus 0 0 s.property.zero s.property.zero
  rw [AddCommMonoid.zero_add] at h
  grind -abstractProof

theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by
  have h := f.plus (-a) a (s.property.neg ha) ha
  rw [AddCommGroup.neg_add_cancel, f.zero] at h
  grind -abstractProof

def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩

theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    ∀ a, (f.image u le).val a → t.val a := by
  rintro _ ⟨a, ha, rfl⟩
  exact f.mem a (le _ ha)

end Hom

namespace Iso

def identity (s : Point B) : Iso s s :=
  ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩

def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩

def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]

def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)

theorem inverse_image (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    e.g.image (e.f.image u le) (e.f.image_le u le) = u := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b, ⟨x, hx, rfl⟩, rfl⟩
    rwa [e.left _ (le _ hx)]
  · intro ha
    exact ⟨_, ⟨a, ha, rfl⟩, e.left a (le _ ha)⟩

theorem order_eq (e : Iso s t) (d : Domain B) :
    d.sum (ind s.val) = d.sum (ind t.val) := by
  refine matching d d s.val t.val (fun a b => s.val a ∧ e.f.map a = b) ?_ ?_ ?_
  · rintro a b ⟨ha, rfl⟩
    exact ⟨ha, e.f.mem _ ha⟩
  · intro a ha
    exact ⟨e.f.map a, fun b => and_iff_right ha⟩
  · intro b hb
    refine ⟨e.g.map b, ?_⟩
    intro a
    constructor
    · rintro ⟨ha, rfl⟩
      exact e.left _ ha
    · rintro rfl
      exact ⟨e.g.mem _ hb, e.right _ hb⟩

end Iso

noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) :=
  quotientDomain d s.property.congruence

theorem lagrange (d : Domain B) (s : Point B) (r : Domain (Space s)) :
    d.card = d.sum (ind s.val) * r.card := by
  have hh := d.uniform r s.property.coset (fun _ _ => rfl)
    (fun q => Quotient.inductionOn q (fun a => ⟨a, rfl⟩))
    (fun q => if (0 : Space s) = q then 1 else 0)
  rw [r.single 0 (fun _ => 1), Nat.mul_one] at hh
  rw [← hh]
  apply congrArg (· * r.card)
  apply d.congr
  intro a
  simp only [ind, eq_comm (a := (0 : Space s)), zero_iff]

theorem order_positive (d : Domain B) (s : Point B) : 0 < d.sum (ind s.val) := by
  have h := positive d 0
  rw [lagrange d s (spaces d s)] at h
  exact Nat.pos_of_mul_pos_right h

theorem order_strict (d : Domain B) (s t : Point B)
    (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) :
    d.sum (ind s.val) < d.sum (ind t.val) := by
  have hh : ∀ a, ind s.val a ≤ ind t.val a := by
    intro a
    by_cases h : s.val a
    · simp [ind, h, le a h]
    · simp [ind, h]
  have hl := mono d hh
  apply Nat.lt_of_le_of_ne hl
  intro he
  apply ne
  apply Subtype.ext
  funext a
  apply propext
  refine ⟨le a, ?_⟩
  intro ha
  have hm := eq_of_sum d hh he a
  by_cases hs : s.val a
  · exact hs
  · simp [ind, hs, ha] at hm

def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩

abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)

def tag (s : Point B) : Shape B := Quotient.mk _ s

theorem tag_iff (s t : Point B) : tag s = tag t ↔ Nonempty (Iso s t) :=
  ⟨Quotient.exact (s := isomorphism B), Quotient.sound (s := isomorphism B)⟩

noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)

theorem rep_tag (r : Shape B) : tag (rep r) = r := Classical.choose_spec (Quotient.exists_rep r)

noncomputable def order (d : Domain B) : Shape B → Nat :=
  Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val))
    (fun _ _ ⟨e⟩ => e.order_eq d)

theorem order_tag (d : Domain B) (s : Point B) :
    order d (tag s) = d.sum (ind s.val) := rfl

noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r

theorem index_tag (d : Domain B) (s : Point B) :
    index d (tag s) = (spaces d s).card :=
  Nat.div_eq_of_eq_mul_right (order_positive d s) (lagrange d s (spaces d s))

noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)

theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a :=
  decide_eq_true_iff

theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) :
    index d (tag t) ∣ index d (tag s) := by
  rw [index_tag, index_tag]
  have h := (below_iff s t).mp le
  exact uniform_divides _ _ (s.property.project t.property h)
    (s.property.project_add t.property h) (s.property.project_onto t.property h)

def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop :=
  tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v

theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t)
    (r : Shape B) :
    ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by
  obtain ⟨e⟩ := (tag_iff _ _).mp ht
  refine matching ps ps (fun u => tag u = r ∧ below u s = true)
    (fun v => tag v = r ∧ below v t = true) (mapsTo e r) ?_ ?_ ?_
  · rintro u _ ⟨hu, h, rfl⟩
    exact ⟨⟨hu, (below_iff _ _).mpr h⟩, ((tag_iff _ _).mpr ⟨e.restrict u h⟩).symm.trans hu,
      (below_iff _ _).mpr (e.f.image_le u h)⟩
  · rintro u ⟨hu, h⟩
    have le := (below_iff _ _).mp h
    exact ⟨e.f.image u le, fun _ => ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨hu, le, he⟩⟩⟩
  · rintro v ⟨hv, h⟩
    have le := (below_iff _ _).mp h
    refine ⟨e.g.image v le, ?_⟩
    intro u
    constructor
    · rintro ⟨_, hu, rfl⟩
      exact e.inverse_image u hu
    · rintro rfl
      exact ⟨((tag_iff _ _).mpr ⟨e.symm.restrict v le⟩).symm.trans hv, e.g.image_le v le,
        e.symm.inverse_image v le⟩

def top (B : Type) [IntModule B] : Point B :=
  ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩

def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩

/-- No subgroup data need to be supplied. The points are actual subgroup
predicates. The type labels are their additive isomorphism classes. -/
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d

noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm

variable {A : Type} [IntModule A] {z : A}

noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)

noncomputable def cyclicInternal (d : Domain A) (z : A) :=
  restrict (points d) (fun s => Cyclic z (inner s.val))

noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) :
    Domain (squareSpan_base hz).Factor :=
  quotientDomain d (squareSpan_base hz).congruence

/-- All-pairs formula on the actual finite group without any auxiliary model
hypotheses. The inner and outer labels are the two bijections of Groups.lean. -/
theorem finite_all (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let m := model b
    let a := (allInternal d).card
    let e := Presentation.E m
    let f := combined (inside (allInternal d)) ((presentation b).outside (canonical hz))
    f (fun _ => 1) = a + e ∧
    pairs z f = a^2 + 2 * a * e + m.shapes.sum (fun t => m.F t / m.index t * m.chainFactor t) :=
  (presentation (baseQuotient d hz)).all_count (canonical hz) (allInternal d)

theorem finite_cyclic (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let c := (cyclicInternal d z).card
    let f := combined (inside (cyclicInternal d z)) (cyclicExt (canonical hz) b)
    f (fun _ => 1) = c + b.card ∧
    pairs z f = c^2 + 2 * c * b.card + b.card * b.sum Model.doubleZero :=
  cyclic_count (canonical hz) hz (cyclicInternal d z) (baseQuotient d hz)

/-- Coordinate models for the square reduction. -/
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)

instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _

def cyclicDomain (n : Nat) : Domain (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem card_eq_length (d : Domain X) : d.card = d.items.length := by
  unfold Domain.card Domain.sum
  induction d.items with
  | nil => rfl
  | cons a l ih => simp [ih, Nat.add_comm]

theorem cyclic_card (n : Nat) : (cyclicDomain n).card = n := by
  rw [card_eq_length]
  exact List.length_finRange

noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)

theorem product_sum (d : Domain X) (e : Domain Y) (a : Domain (X × Y))
    (f : X × Y → Nat) : a.sum f = d.sum fun x => e.sum fun y => f (x,y) := by
  rw [a.split d Prod.fst]
  apply d.congr
  intro x
  rw [a.split e Prod.snd]
  apply e.congr
  intro y
  refine Eq.trans ?_ (a.single (x,y) f)
  apply a.congr
  rintro ⟨u,v⟩
  simp only [Prod.mk.injEq]
  by_cases hu : u = x <;> by_cases hv : v = y <;> simp [Ne.symm, *]

theorem product_card (d : Domain X) (e : Domain Y) (a : Domain (X × Y)) :
    a.card = d.card * e.card := by
  rw [Domain.card, product_sum d e, d.const]
  rfl

theorem fin_smul (n : Nat) [NeZero n] (a b : Nat) :
    a • Fin.ofNat n b = Fin.ofNat n (a*b) := by
  induction a with
  | zero => rw [NatModule.zero_nsmul, Nat.zero_mul, Fin.ofNat_zero]
  | succ a ih =>
    rw [NatModule.add_one_nsmul, ih, Nat.succ_mul]
    exact Fin.ext (Nat.add_mod _ _ _).symm

theorem fin_one (n : Nat) [NeZero n] (a : Nat) : a • (1 : Fin n) = Fin.ofNat n a := by
  rw [show (1 : Fin n) = Fin.ofNat n 1 by rfl, fin_smul, Nat.mul_one]

theorem fin_zero_iff (n : Nat) [NeZero n] (a : Nat) :
    Fin.ofNat n a = 0 ↔ n ∣ a := by
  rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_zero]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem period_reduce {n : Nat} {a : A} (h : n • a = 0) (k : Nat) :
    (k % n) • a = k • a := by
  conv => rhs; rw [← Nat.mod_add_div k n]
  rw [NatModule.add_nsmul, Nat.mul_comm n, NatModule.mul_nsmul, h,
    NatModule.nsmul_zero, AddCommMonoid.add_zero]

theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) :
    (x+y).val • a = x.val • a + y.val • a := by
  rw [Fin.val_add, period_reduce h, NatModule.add_nsmul]

variable {k : Nat} [NeZero k]

def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k

theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by
  have := NeZero.ne k
  exact Nat.mod_eq_of_lt (by omega)

theorem half_nonzero (k : Nat) [NeZero k] : half k ≠ 0 := by
  intro h
  have := half_val k
  rw [h, Fin.val_zero] at this
  exact NeZero.ne k this.symm

theorem half_double (k : Nat) [NeZero k] : half k + half k = 0 := by
  apply Fin.ext
  rw [Fin.val_add, half_val, ← Nat.two_mul, Nat.mod_self, Fin.val_zero]

theorem two_remainders {j : Nat} (hj : j < 2*k) : k ∣ j ↔ j = 0 ∨ j = k := by
  constructor
  · intro h
    by_cases hlt : j < k
    · exact .inl (Nat.eq_zero_of_dvd_of_lt h hlt)
    · have hsub := Nat.dvd_sub h (Nat.dvd_refl k)
      have := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
      exact .inr (by omega)
  · rintro (rfl | rfl)
    · exact Nat.dvd_zero _
    · exact Nat.dvd_refl _

theorem half_cases (x : Fin (2*k)) : x+x = 0 ↔ x = 0 ∨ x = half k := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_zero, ← Nat.two_mul] at hh
    have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (Nat.dvd_of_mod_eq_zero hh)
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, half_val]
    exact (two_remainders x.isLt).mp hd
  · rintro (rfl | rfl)
    · exact AddCommMonoid.add_zero _
    · exact half_double k

omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) :
    (2*k) • b = 0 := by
  rw [NatModule.mul_nsmul, he, NatModule.add_one_nsmul, NatModule.one_nsmul, h]

def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) :=
  (x.1 - x.2.val • b, x.2)

theorem shear_bijective (b : A) :
    Function.Injective (shear k b) ∧ Function.Surjective (shear k b) := by
  constructor
  · rintro ⟨a,i⟩ ⟨c,j⟩ he
    simp only [shear, Prod.mk.injEq] at he
    obtain ⟨h, rfl⟩ := he
    have : a = c := by grind -abstractProof
    rw [this]
  · rintro ⟨a,i⟩
    refine ⟨(a + i.val • b, i), ?_⟩
    simp [shear, AddCommGroup.add_sub_cancel]

theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) :
    shear k b (x+y) = shear k b x + shear k b y := by
  apply Prod.ext
  · change x.1 + y.1 - (x.2+y.2).val • b = (x.1 - x.2.val • b) + (y.1 - y.2.val • b)
    rw [finite_add h]
    grind -abstractProof
  · rfl

theorem shear_square {a b : A} (he : k • b = a) :
    shear k b (a, half k) = (0, half k) := by
  simp [shear, half_val, he, AddCommGroup.sub_self]

def halve (a : Fin (2*k)) := Fin.ofNat k a.val

theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by
  rw [halve, fin_zero_iff, two_remainders a.isLt, Fin.ext_iff, Fin.ext_iff, Fin.val_zero, half_val]

theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by
  apply Fin.ext
  rw [halve, halve, halve, Fin.val_add, Fin.val_ofNat, Fin.val_add, Fin.val_ofNat,
    Fin.val_ofNat, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2), Nat.add_mod]

theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by
  exact ⟨⟨a.val, by omega⟩, Fin.ofNat_val_eq_self a⟩

/-- The only obstruction to removing the other coordinates of z is solving
k b = a. The next lemma supplies b for the shortest supported coordinate. -/
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩

omit [NeZero k] in
theorem supports_root {m : Nat} [NeZero m] (x : Fin (2*m)) (hx : x+x = 0)
    (h : x ≠ 0 → k ∣ m) : ∃ b, k • b = x := by
  by_cases he : x = 0
  · exact ⟨0, (NatModule.nsmul_zero k).trans he.symm⟩
  obtain ⟨d, hd⟩ := h he
  refine ⟨Fin.ofNat (2*m) d, ?_⟩
  rw [fin_smul, ← hd]
  exact (Or.resolve_left ((half_cases x).mp hx) he).symm

theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat)
    (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) :
    ∃ b, (2^j) • b = x := by
  have h (i : ι) : ∃ b, (2^j) • b = x i :=
    supports_root (x i) (congrFun hx i) (fun h => Nat.pow_dvd_pow _ (hs i h))
  exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

/-- Fin (2 * 2^j) is replaced by Fin (2^j). Coordinates of smaller
exponent are allowed when their entries in the distinguished square vanish.
An additional direct factor can be left fixed. -/
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat)
    (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type)
    [IntModule R] :
    Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) :=
  reduced (Prod.ext (AddCommMonoid.zero_add _) hx)
    (b := ((0 : R), Classical.choose (shortest_root e j x hx hs)))
    (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))

namespace TwoFactors

def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left

theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by omega

def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.zero_nsmul]
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.one_nsmul]

theorem three_squares (z : Fin 2 × Fin (2*k)) (hz : z+z=0) (hn : z ≠ 0) :
    z = (0, half k) ∨ z = (1,0) ∨ z = (1,half k) := by
  obtain ⟨u,v⟩ := z
  have hv : v+v=0 := congrArg Prod.snd hz
  have he := (half_cases v).mp hv
  change (u,v) ≠ (0,0) at hn
  rcases bit u with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all

/-- The long square has a half, so no additive automorphism carries it to
a short square. The two short squares are equivalent by a shear. -/
theorem long_even (h : 2 ∣ k) :
    ∃ x : Fin 2 × Fin (2*k), x+x=(0,half k) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨(0, Fin.ofNat _ d), Prod.ext (AddCommMonoid.add_zero _) ?_⟩
  change Fin.ofNat (2*k) d + Fin.ofNat (2*k) d = half k
  have he := fin_smul (2*k) 2 d
  rw [NatModule.add_one_nsmul, NatModule.one_nsmul, ← hd] at he
  exact he

theorem short_not_even (a : A) (x : Fin 2 × A) : x+x ≠ (1,a) := by
  intro h
  have hx : x.1+x.1=1 := congrArg Prod.fst h
  omega

theorem different_orbits (h : 2 ∣ k) (f : (Fin 2 × Fin (2*k)) → Fin 2 × Fin (2*k))
    (hf : ∀ a b, f (a+b) = f a + f b) (u : Fin (2*k)) :
    f (0, half k) ≠ (1,u) := by
  obtain ⟨x,hx⟩ := long_even h
  rw [← hx, hf]
  exact short_not_even u _

def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)

theorem toggle_iso (a : A) (h : a+a=0) :
    Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧
    (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by
  have hc : ∀ x, toggle a (toggle a x) = x := by
    rintro ⟨u,b⟩
    rcases bit u with rfl | rfl <;>
      simp [toggle, NatModule.zero_nsmul, NatModule.one_nsmul] <;> grind -abstractProof
  exact ⟨fun x y e => (hc x).symm.trans ((congrArg (toggle a) e).trans (hc y)),
    fun x => ⟨_, hc x⟩, fun x y => Prod.ext rfl ((short a h).plus x y),
    by simp [toggle, NatModule.one_nsmul, AddCommGroup.sub_self]⟩

def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)

theorem ab_image (k : Nat) [NeZero k] (i : Nat) :
    (long k).map (i • ab k) = diag k i := by
  change (i • (1 : Fin 2), halve (i • (1 : Fin (2*k)))) = _
  rw [fin_one, fin_one]
  exact Prod.ext rfl (Fin.ext (Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)))

theorem ab_half (h : 2 ∣ k) : k • ab k = (0,half k) := by
  change (k • (1 : Fin 2), k • (1 : Fin (2*k))) = _
  rw [fin_one, fin_one, (fin_zero_iff _ _).mpr h]
  rfl

theorem ab_order (h : 2 ∣ k) (i : Nat) :
    (long k).map (i • ab k) = 0 ↔ k ∣ i := by
  rw [ab_image]
  change (Fin.ofNat 2 i, Fin.ofNat k i) = (0,0) ↔ _
  rw [Prod.mk.injEq, fin_zero_iff, fin_zero_iff]
  exact ⟨And.right, fun he => ⟨Nat.dvd_trans h he, he⟩⟩

theorem ab_labels (h : 2 ∣ k) (i j : Nat) :
    generated ((0 : Fin 2), half k) (i • ab k, true) =
    generated ((0 : Fin 2), half k) (j • ab k, true) ↔ i % k = j % k := by
  have hz : ((0 : Fin 2), half k) + (0,half k) = 0 :=
    Prod.ext (AddCommMonoid.zero_add _) (half_double k)
  rw [← (long k).point_map hz, ← (long k).point_map hz, (long k).point_eq_iff,
    ab_image, ab_image, diag, diag, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat,
    Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat]
  exact ⟨And.right, fun e => ⟨by rw [← Nat.mod_mod_of_dvd i h, e, Nat.mod_mod_of_dvd _ h], e⟩⟩

theorem repeated (h : 2 ∣ k) (j : Fin k) (i : Fin (2*k)) :
    generated ((0 : Fin 2), half k) (i.val • ab k, true) =
    generated ((0 : Fin 2), half k) (j.val • ab k, true) ↔
      i.val = j.val ∨ i.val = j.val + k := by
  rw [ab_labels h, Nat.mod_eq_of_lt j.isLt]
  by_cases hi : i.val < k
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem omitted (h : 2 ∣ k) (j : Fin k) (u : Fin 2) (hu : u ≠ Fin.ofNat 2 j.val) (i : Nat) :
    (long k).point (u,j) ≠ generated ((0 : Fin 2), half k) (i • ab k, true) := by
  have hz : ((0 : Fin 2), half k) + (0,half k) = 0 :=
    Prod.ext (AddCommMonoid.zero_add _) (half_double k)
  rw [← (long k).point_map hz, Ne, (long k).point_eq_iff, ab_image, diag, Prod.mk.injEq]
  rintro ⟨rfl, rfl⟩
  exact hu (Fin.ext (Nat.mod_mod_of_dvd i h).symm)

end TwoFactors
end Dicyclic.Types

end
section -- PSOS

/-!
Arithmetic of the PSOS test, taking the group-theoretic counts as inputs.
In the even case one order already witnesses the obstruction. In the odd
case the three rows of counts are indexed by divisors d of n. Primality
is unnecessary in the arithmetic step for the number of lines.
-/

namespace Dicyclic.PSOS

/-- Cancel 2 from a multiple of an odd number without factoring it. -/
theorem cancel_two {a b : Nat} (h : 1 + 2*a ∣ 2*b) : 1 + 2*a ∣ b := by
  have hd := Nat.dvd_mul_right_of_dvd h a
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [show b + 2*b*a = (1 + 2*a)*b by grind]
  exact Nat.dvd_mul_right _ _

theorem cancel_twos (t : Nat) {a b : Nat} (h : 1 + 2*a ∣ 2^t*b) : 1 + 2*a ∣ b := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    apply ih
    apply cancel_two
    rw [Nat.pow_succ, Nat.mul_comm (2^t), Nat.mul_assoc] at h
    exact h

/-- With n = 2^m l, the proposed count for order 2^(m+1) cannot divide
the group order. The argument works even without assuming l is odd. -/
theorem even_obstruction (m l k : Nat) (hl : 0 < l) (hk : 0 < k) :
    ¬ (1 + 2*l*k ∣ 2^(m+2)*l) := by
  rw [Nat.mul_assoc 2 l k]
  intro h
  have hle := Nat.le_of_dvd hl (cancel_twos (m+2) h)
  have := Nat.le_mul_of_pos_right l hk
  omega

/-- All three divisibility conditions for a given d. -/
def rows (n d a : Nat) : Prop :=
  a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n

theorem rows_iff {n d : Nat} (hn : 0 < n) (hd : d ∣ n) (a : Nat) :
    rows n d a ↔ a ∣ 4*d := by
  have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hprod : n/d * (4*d) = 4*n := by
    rw [Nat.mul_left_comm, Nat.div_mul_cancel hd]
  constructor
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left hq
    rw [hprod]
    exact h.2.2
  · intro h
    have h1 : a ∣ 4*n := Nat.dvd_trans h (Nat.mul_dvd_mul_left _ hd)
    refine ⟨h1, h1, ?_⟩
    exact hprod ▸ Nat.mul_dvd_mul_left (n/d) h

def allRows (n : Nat) (a : Nat → Nat) : Prop :=
  ∀ d, d ∣ n → rows n d (a d)

theorem odd_reduction {n : Nat} (hn : 0 < n) (a : Nat → Nat) :
    allRows n a ↔ ∀ d, d ∣ n → a d ∣ 4*d :=
  ⟨fun h d hd => (rows_iff hn hd _).mp (h d hd),
   fun h d hd => (rows_iff hn hd _).mpr (h d hd)⟩

theorem one_or_four {n : Nat} (hn : 0 < n) (a : Nat → Nat)
    (h : ∀ d, d ∣ n → a d = 1 ∨ a d = 4) : allRows n a := by
  apply (odd_reduction hn a).mpr
  intro d hd
  rcases h d hd with e | e
  · rw [e]
    exact Nat.one_dvd _
  · rw [e]
    exact Nat.dvd_mul_right _ _

/-- Geometric sum 1 + p + ... + p^(r−1), with the empty sum at rank zero. -/
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r

theorem geometric (p r : Nat) (hp : 1 ≤ p) :
    p^r = 1 + (p-1) * lines p r := by
  induction r with
  | zero => simp [lines]
  | succ r ih =>
    rw [Nat.pow_succ, ih, lines, Nat.mul_add, Nat.mul_one,
      ← Nat.add_assoc, Nat.add_sub_of_le hp]
    grind

theorem lines_mono (p i j : Nat) (h : i ≤ j) : lines p i ≤ lines p j := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      rw [lines, lines]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih i (by omega))) _

/-- Complete arithmetic test for the line count. -/
theorem rank_test {p r : Nat} (hp : 3 ≤ p) (hr : 1 ≤ r) :
    lines p r ∣ 4*p ↔ r = 1 ∨ p = 3 ∧ r = 2 := by
  constructor
  · intro hd
    by_cases h1 : r = 1
    · exact Or.inl h1
    by_cases h2 : r = 2
    · subst r
      simp [lines] at hd
      have h4 : 1 + p ∣ 4 := by
        apply (Nat.dvd_add_iff_left hd).mpr
        rw [show 4 + 4*p = (1+p)*4 by grind]
        exact Nat.dvd_mul_right _ _
      have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have hle := Nat.le_of_dvd (by omega : 0 < 4*p) hd
    have h3 := lines_mono p 3 r (by omega)
    have hp2 := Nat.mul_le_mul_left p hp
    simp [lines, Nat.mul_add] at h3
    omega
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp [lines]
    · decide

theorem rank_necessary {n p r : Nat} {a : Nat → Nat} (hn : 0 < n)
    (h : allRows n a) (hd : p ∣ n) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (count : a p = lines p r) : r = 1 ∨ p = 3 ∧ r = 2 := by
  apply (rank_test hp hr).mp
  rw [← count]
  exact (odd_reduction hn a).mp h p hd

theorem obstruction_36 : ¬ 13 ∣ 36 := by decide

theorem obstruction_100 : ¬ 6 ∣ 100 := by decide

/-- A histogram passes when every positive entry divides the group order. -/
def passes (order : Nat) (count : Nat → Nat) :=
  ∀ q, 0 < count q → count q ∣ order

theorem even_fails {m l k : Nat} {count : Nat → Nat} (hl : 0 < l) (hk : 0 < k)
    (at_sylow : count (2^(m+1)) = 1 + 2*l*k) :
    ¬ passes (4*(2^m*l)) count := by
  intro h
  have hd := h _ (at_sylow.symm ▸ (by omega : 0 < 1 + 2*l*k))
  rw [at_sylow] at hd
  apply even_obstruction m l k hl hk
  rw [Nat.pow_add]
  rw [show 2^m * 2^2 * l = 4*(2^m*l) by grind]
  exact hd

/-- Identification of the histogram by its three rows, supplied by the
subgroup parametrization when n is odd. -/
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)

variable {n : Nat} {a count : Nat → Nat}

theorem Histogram.criterion (tab : Histogram n a count) (hn : 0 < n) :
    passes (4*n) count ↔ allRows n a := by
  constructor
  · intro h d hd
    have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    unfold rows
    rw [← tab.row₄ d hd, ← tab.row₁ d hd]
    have h1 := h d (by rw [tab.row₁ d hd]; exact tab.positive d hd)
    exact ⟨h1, h1, h _ (by rw [tab.row₄ d hd]; exact Nat.mul_pos hq (tab.positive d hd))⟩
  · intro h q hq
    obtain ⟨d, hd, rfl | rfl | rfl⟩ := tab.support q hq
    · rw [tab.row₁ q hd]
      exact (h q hd).1
    · rw [tab.row₂ d hd]
      exact (h d hd).2.1
    · rw [tab.row₄ d hd]
      exact (h d hd).2.2

theorem Histogram.reduction (tab : Histogram n a count) (hn : 0 < n) :
    passes (4*n) count ↔ ∀ d, d ∣ n → a d ∣ 4*d :=
  (tab.criterion hn).trans (odd_reduction hn a)

theorem Histogram.sufficient (tab : Histogram n a count) (hn : 0 < n)
    (h : ∀ d, d ∣ n → a d = 1 ∨ a d = 4) : passes (4*n) count :=
  (tab.criterion hn).mpr (one_or_four hn a h)

theorem Histogram.rank (tab : Histogram n a count) (hn : 0 < n)
    (h : passes (4*n) count) {p r : Nat} (hd : p ∣ n) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (lines_count : a p = lines p r) : r = 1 ∨ p = 3 ∧ r = 2 :=
  rank_necessary hn ((tab.criterion hn).mp h) hd hp hr lines_count

theorem Histogram.thirteen (tab : Histogram n a count) (hn : 0 < n)
    (hd : 9 ∣ n) (h9 : a 9 = 13) : ¬ passes (4*n) count := by
  intro h
  have hdvd := (tab.reduction hn).mp h 9 hd
  rw [h9] at hdvd
  exact obstruction_36 hdvd

theorem counterexample {f : Nat → Nat} (h5 : f 5 = 6) : ¬ passes 100 f := by
  intro h
  have hd := h 5 (by rw [h5]; decide)
  rw [h5] at hd
  exact obstruction_100 hd

end Dicyclic.PSOS

end
section -- OrderTypes

/-!
Subgroup orders for the inversion extension. We use only the ambient
element enumerations. In particular the subgroup families, cosets and
the order histogram are constructed from their defining predicates.
-/
namespace Dicyclic.OrderTypes

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section

variable {X Y : Type}

def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)

theorem sz_pos {d : Domain X} {p : X → Prop} (x : X) (h : p x) : 0 < sz d p := by
  have hh : ∀ y, (if x = y then 1 else 0) ≤ ind p y := by
    intro y
    by_cases he : x = y
    · subst y
      simp [ind, h]
    · simp [he]
  have hs := mono d hh
  rw [d.single x (fun _ => 1)] at hs
  exact hs

theorem sz_full (d : Domain X) : sz d (fun _ => True) = d.card := by
  apply d.congr
  intro x
  simp [ind]

theorem sz_one (d : Domain X) (x : X) : sz d (fun y => y = x) = 1 := by
  refine Eq.trans ?_ (d.single x (fun _ => 1))
  apply d.congr
  intro y
  by_cases h : x = y
  · subst y
    simp [ind]
  · simp [ind, h, Ne.symm h]

theorem sz_mono {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x) :
    sz d p ≤ sz d q := by
  apply mono
  intro x
  by_cases hp : p x
  · simp [ind, hp, h _ hp]
  · simp [ind, hp]

theorem eq_of_incl {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x)
    (e : sz d p = sz d q) : p = q := by
  have le : ∀ x, ind p x ≤ ind q x := by
    intro x
    by_cases hp : p x
    · simp [ind, hp, h _ hp]
    · simp [ind, hp]
  funext x
  have hh := eq_of_sum d le e x
  by_cases hp : p x <;> by_cases hq : q x <;> simp [ind, hp, hq] at hh ⊢

theorem sz_iff {d : Domain X} {p : X → Prop} : 0 < sz d p ↔ ∃ x, p x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e : ind p = fun _ => 0 := by
      funext x
      exact ite_eq_right (fun hx => hn ⟨x, hx⟩)
    unfold sz at h
    rw [e, d.const, Nat.mul_zero] at h
    omega
  · rintro ⟨x, hx⟩
    exact sz_pos x hx

theorem sz_union {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → ¬ q x) :
    sz d (fun x => p x ∨ q x) = sz d p + sz d q := by
  unfold sz
  rw [← d.add]
  apply d.congr
  intro x
  by_cases hp : p x
  · simp [ind, hp, h x hp]
  · simp [ind, hp]

theorem sz_unique {d : Domain X} {p : X → Prop} (x : X) (hx : p x)
    (hu : ∀ y, p y → y = x) : sz d p = 1 := by
  rw [show p = (fun y => y = x) from funext fun y =>
    propext ⟨hu y, fun h => h.symm ▸ hx⟩]
  exact sz_one _ _

/-- Count a selected source by the exact size of its fibers. -/
theorem sum_fibers (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop)
    (w : Y → Nat) (hw : ∀ y, sz d (fun x => p x ∧ f x = y) = w y) :
    sz d p = e.sum w := by
  unfold sz
  rw [d.split e f]
  apply e.congr
  intro y
  rw [← hw y]
  apply d.congr
  intro x
  by_cases h : f x = y <;> simp [h, ind]

theorem uniform_fibers (d : Domain X) (e : Domain Y) (f : X → Y)
    (p : X → Prop) (q : Y → Prop) (k : Nat)
    (image : ∀ x, p x → q (f x))
    (hw : ∀ y, q y → sz d (fun x => p x ∧ f x = y) = k) :
    sz d p = k * sz e q := by
  unfold sz
  rw [← e.mulLeft]
  apply sum_fibers d e f p
  intro y
  by_cases hy : q y
  · simp [ind, hy, hw y hy]
  · have hh : ind (fun x => p x ∧ f x = y) = fun _ => 0 := by
      funext x
      apply ite_eq_right
      rintro ⟨hx, rfl⟩
      exact hy (image _ hx)
    simp only [sz, hh, d.const, Nat.mul_zero, ind, hy, ite_false]

theorem match_sel (d : Domain X) (e : Domain Y) {p : X → Prop} {q : Y → Prop}
    (rel : X → Y → Prop)
    (hs : ∀ x y, rel x y → p x ∧ q y)
    (hl : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z)
    (hr : ∀ y, q y → ∃ x, ∀ z, rel z y ↔ x = z) : sz d p = sz e q :=
  matching d e p q rel hs hl hr

variable {A B : Type} [IntModule A] [IntModule B] {z : A}

def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)

theorem size_pos (D : Domain A) (s : Point A) : 0 < size D s :=
  sz_pos _ s.property.zero

theorem size_dvd (D : Domain A) (s : Point A) : size D s ∣ D.card :=
  ⟨_, lagrange D s (spaces D s)⟩

theorem space_size (D : Domain A) (s : Point A) : (spaces D s).card = D.card / size D s := by
  rw [lagrange D s (spaces D s)]
  exact (Nat.mul_div_cancel_left _ (size_pos D s)).symm

theorem k_dvd {D : Domain A} {q : Nat} (h : 0 < k D q) : q ∣ D.card := by
  obtain ⟨s, rfl⟩ := sz_iff.mp h
  exact size_dvd _ _

def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])

def groups (D : Domain A) (z : A) :=
  restrict (predicates (doubleDom D)) (Sub z)

def order (D : Domain A) (H : A × Bool → Prop) :=
  sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))

def counts (D : Domain A) (z : A) (q : Nat) :=
  sz (groups D z) (fun H => order D H.val = q)

omit [IntModule A] in
theorem order_card (D : Domain A) (H : A × Bool → Prop) :
    order D H = sz (doubleDom D) H := by
  let d := doubleDom D
  have side (b : Bool) : sz D (fun x => H (x,b)) = sz d (fun g => H g ∧ g.2 = b) := by
    refine match_sel D d (fun x g => H (x,b) ∧ (x,b) = g) ?_ ?_ ?_
    · rintro x _ ⟨h, rfl⟩
      exact ⟨h, h, rfl⟩
    · intro x h
      exact ⟨(x,b), fun g => and_iff_right h⟩
    · rintro ⟨x,c⟩ ⟨h, rfl⟩
      exact ⟨x, fun y => by simp; grind -abstractProof⟩
  rw [order, side, side, ← sz_union (fun g h k => by simp [h.2] at k)]
  apply congrArg (sz d)
  funext g
  cases h : g.2 <;> simp

omit [IntModule A] in
theorem group_order (D : Domain A) : (doubleDom D).card = 2 * D.card := by
  simpa only [order, sz_full, Nat.two_mul] using
    (order_card D (fun _ => True)).symm

theorem inner_order (D : Domain A) (s : Point A) : order D (inner s.val) = size D s := by
  unfold order
  have h : ind (fun x => inner s.val (x,true)) = (fun _ => 0) := by
    funext x
    simp [inner, ind]
  unfold sz
  rw [h, D.const, Nat.mul_zero, Nat.add_zero]
  rfl

theorem outer_order (D : Domain A) (s : Point A) (a : A) :
    order D (outer s.val a) = 2 * size D s := by
  rw [order, Nat.two_mul]
  apply congrArg (_ + ·)
  refine Eq.trans ?_ (D.translate (ind s.val) (-a))
  apply D.congr
  intro x
  simp [ind, outer, AddCommGroup.sub_eq_add_neg]

theorem proj_fiber (D : Domain A) (p : Projection z B) (hz : z ≠ 0) (b : B) :
    sz D (fun x => p.map x = b) = 2 := by
  obtain ⟨a, rfl⟩ := p.surj b
  have e : (fun x => p.map x = p.map a) = fun x => x = a ∨ x = a+z := by
    funext x
    have h := (p.kernel (x-a))
    rw [p.map_minus] at h
    simp only [squareSpan] at h
    grind -abstractProof
  rw [e, sz_union (by intro x h; subst x; grind -abstractProof), sz_one, sz_one]

theorem pre_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : B → Prop) : sz D (p.pre s) = 2 * sz E s := by
  apply uniform_fibers D E p.map _ _ _ (fun _ h => h)
  intro b hb
  have e : (fun x => s (p.map x) ∧ p.map x = b) = fun x => p.map x = b := by
    funext x
    exact propext ⟨And.right, fun h => ⟨by rwa [h], h⟩⟩
  rw [e, proj_fiber D p hz]

theorem quotient_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) :
    D.card = 2 * E.card := by
  rw [← sz_full D, ← sz_full E]
  exact pre_card D E p hz (fun _ => True)

theorem label_order (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : Point B) (q : Space s) : order D (p.extLabel s.property q) = 4 * size E s := by
  refine Quotient.inductionOn q ?_
  intro b
  obtain ⟨a, rfl⟩ := p.surj b
  change order D (p.label s.val (p.map a)) = _
  rw [p.label_map, outer_order D ⟨_, p.pre_base s.property⟩ a]
  change 2 * sz D (p.pre s.val) = _
  rw [pre_card D E p hz]
  unfold size
  omega


def flag (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (hp : p) : flag p = 1 := ite_eq_left hp
@[simp] theorem flag_false {p : Prop} (hp : ¬p) : flag p = 0 := ite_eq_right hp

theorem single_flag (D : Domain X) (x : X) (w : X → Nat) :
    D.sum (fun y => flag (x = y) * w y) = w x := by
  refine Eq.trans ?_ (D.single x w)
  apply D.congr
  intro y
  by_cases h : x = y <;> simp [h]

theorem zero_all (D : Domain X) {w : X → Nat} (h : ∀ x, w x = 0) : D.sum w = 0 := by
  rw [show w = (fun _ => 0) from funext h, D.const, Nat.mul_zero]

/-- Sum over a disjoint union of fibers using any bijective parametrization. -/
theorem sum_labels {Z : Type} {V : Y → Type}
    (d : Domain X) (e : Domain Y) (r : ∀ y, Domain (V y)) (g : Domain Z)
    (f : Sum X (Sigma V) → Z) (hi : Function.Injective f) (hs : Function.Surjective f)
    (w : Z → Nat) :
    g.sum w = d.sum (fun x => w (f (.inl x))) +
      e.sum (fun y => (r y).sum (fun v => w (f (.inr ⟨y,v⟩)))) := by
  let c := fun j z => flag (f j = z) * w z
  have one (j) : g.sum (c j) = w (f j) := single_flag g _ _
  have coll (z : Z) : d.sum (fun x => c (.inl x) z) +
      e.sum (fun y => (r y).sum (fun v => c (.inr ⟨y,v⟩) z)) = w z := by
    obtain ⟨x | ⟨y,v⟩, rfl⟩ := hs z
    · have h1 : d.sum (fun u => c (.inl u) (f (.inl x))) = w (f (.inl x)) := by
        refine Eq.trans ?_ (single_flag d x (fun _ => w (f (.inl x))))
        apply d.congr
        intro u
        by_cases h : x = u
        · subst u
          simp [c]
        · have hne : f (.inl u) ≠ f (.inl x) := fun j => h (Sum.inl.inj (hi j)).symm
          simp [c, h, hne]
      rw [h1]
      apply Nat.add_eq_left.mpr
      apply zero_all
      intro y
      apply zero_all
      intro v
      have hne : f (.inr ⟨y,v⟩) ≠ f (.inl x) := fun j => nomatch hi j
      simp [c, hne]
    · have h0 : d.sum (fun u => c (.inl u) (f (.inr ⟨y,v⟩))) = 0 := by
        apply zero_all
        intro x
        have hne : f (.inl x) ≠ f (.inr ⟨y,v⟩) := fun j => nomatch hi j
        simp [c, hne]
      rw [h0, Nat.zero_add]
      refine Eq.trans ?_ (single_flag e y (fun _ => w (f (.inr ⟨y,v⟩))))
      apply e.congr
      intro t
      by_cases h : y = t
      · subst t
        rw [flag_true rfl, Nat.one_mul]
        refine Eq.trans ?_ (single_flag (r y) v (fun _ => w (f (.inr ⟨y,v⟩))))
        apply (r y).congr
        intro u
        by_cases hv : v = u
        · subst u
          simp [c]
        · have hne : f (.inr ⟨y,u⟩) ≠ f (.inr ⟨y,v⟩) := by
            intro eq
            have hh := hi eq
            cases hh
            exact hv rfl
          simp [c, hv, hne]
      · rw [flag_false h, Nat.zero_mul]
        apply zero_all
        intro u
        have hne : f (.inr ⟨t,u⟩) ≠ f (.inr ⟨y,v⟩) := by
          intro eq
          have hh := hi eq
          cases hh
          exact h rfl
        simp [c, hne]
  conv => rhs; simp only [← one]
  rw [d.swap g]
  have swap2 (y : Y) :
      (r y).sum (fun v => g.sum (c (.inr ⟨y,v⟩))) =
      g.sum (fun z => (r y).sum (fun v => c (.inr ⟨y,v⟩) z)) := (r y).swap g _
  simp only [swap2]
  rw [e.swap g, ← g.add]
  exact g.congr fun z => (coll z).symm

/-- Count subgroups of G, each exactly once. -/
theorem count_split (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (q : Nat) :
    counts D z q = k D q + (points E).sum
      (fun s => E.card / size E s * flag (4 * size E s = q)) := by
  let f : Sum (Point A) (Sigma (Space (B := B))) → {H // Sub z H} :=
    fun l => match l with
    | .inl u => ⟨inner u.val, inner_sub z u.property⟩
    | .inr ⟨s,r⟩ => ⟨p.extLabel s.property r, ((p.extLabel_range _).mpr ⟨_, _, r, rfl⟩).1⟩
  have hi : Function.Injective f := by
    rintro (u | ⟨s,x⟩) (v | ⟨t,y⟩) h
    · exact congrArg Sum.inl (Subtype.ext (inner_eq_iff.mp (congrArg Subtype.val h)))
    · exact (distinct_ext p _ t y (congrArg Subtype.val h)).elim
    · exact (distinct_ext p _ s x (congrArg Subtype.val h).symm).elim
    · have hh : p.extLabel s.property x = p.extLabel t.property y := congrArg Subtype.val h
      have he : s = t := Subtype.ext (p.extLabel_base x y hh)
      subst t
      rw [(p.extLabel_injective s.property x y).mp hh]
  have hs : Function.Surjective f := by
    rintro ⟨H,h⟩
    obtain ⟨u | ⟨s,x⟩, rfl⟩ := (all_range p H).mp h
    · exact ⟨.inl u.val, rfl⟩
    · exact ⟨.inr ⟨s,x⟩, rfl⟩
  unfold counts sz
  rw [sum_labels (points D) (points E) (spaces E) (groups D z) f hi hs]
  congr 1
  · apply (points D).congr
    intro x
    simp [ind, f, inner_order D x]
  · apply (points E).congr
    intro s
    rw [← space_size, ← Domain.const]
    apply (spaces E s).congr
    intro r
    by_cases h : 4 * size E s = q <;> simp [ind, f, label_order D E p hz s r, flag, h]

theorem count_order (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (q : Nat) :
    counts D z q = k D q + if 4 ∣ q then E.card / (q/4) * k E (q/4) else 0 := by
  rw [count_split D E p hz]
  apply congrArg (k D q + ·)
  by_cases h : 4 ∣ q
  · rw [ite_eq_left h, k, sz, ← Domain.mulLeft]
    apply (points E).congr
    intro s
    by_cases hq : size E s = q/4
    · have e := Nat.div_mul_cancel h
      have e' : 4*(q/4)=q := by omega
      simp [hq, e', ind]
    · have ne : 4 * size E s ≠ q := by omega
      simp [ne, hq, ind]
  · rw [ite_eq_right h]
    apply zero_all
    intro s
    have ne : 4 * size E s ≠ q := fun he => h ⟨_, he.symm⟩
    simp [ne]


/-! Elementary facts on finite modules used below. -/
theorem sz_inj (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop)
    (hi : ∀ x y, p x → p y → f x = f y → x = y) :
    sz d p = sz e (fun y => ∃ x, p x ∧ f x = y) := by
  refine match_sel d e (fun x y => p x ∧ f x = y) ?_ ?_ ?_
  · exact fun x _ h => ⟨h.1, x, h⟩
  · exact fun x hx => ⟨f x, fun _ => and_iff_right hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x, fun y => ⟨fun h => hi x y hx h.1 h.2.symm, ?_⟩⟩
    rintro rfl
    exact ⟨hx,rfl⟩

theorem sz_le (d : Domain X) (p : X → Prop) : sz d p ≤ d.card := by
  rw [← sz_full]
  exact sz_mono fun _ _ => trivial

theorem le_of_inj (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f) :
    d.card ≤ e.card := by
  rw [← sz_full d, sz_inj d e f _ (fun _ _ _ _ h => hi h)]
  exact sz_le _ _

def finDom (n : Nat) : Domain (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem fin_card (n : Nat) : (finDom n).card = n := by
  change ((List.finRange n).map (Function.const _ 1)).sum = _
  rw [List.map_const, List.sum_replicate_nat, List.length_finRange, Nat.mul_one]

def top (A : Type) [IntModule A] : Point A :=
  ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩

def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩

theorem top_size (D : Domain A) : size D (top A) = D.card := sz_full D
theorem bot_size (D : Domain A) : size D (bot A) = 1 := sz_one _ _

theorem least {f : Nat → Prop} (a : Nat) (ha : f a) :
    ∃ m, f m ∧ ∀ n, f n → m ≤ n := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ n, n < a ∧ f n
    · obtain ⟨n,hn,hf⟩ := h
      exact ih n hn hf
    · exact ⟨a,ha, fun n hf => Nat.le_of_not_gt (fun hn => h ⟨n,hn,hf⟩)⟩

def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t

theorem smul_diff {x : A} {i j : Nat} (hij : i ≤ j) (he : i • x = j • x) :
    (j-i) • x = 0 := by
  have h : (j-i) • x + i • x = i • x := by
    rw [← NatModule.add_nsmul, Nat.sub_add_cancel hij, he]
  grind -abstractProof

theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by
  have ex : ∃ t : Nat, 0 < t ∧ t • x = 0 := by
    apply Classical.byContradiction
    intro no
    let f : Fin (D.card+1) → A := fun i => i.val • x
    have hf : Function.Injective f := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact (no ⟨_, Nat.sub_pos_of_lt lt, smul_diff (Nat.le_of_lt lt) e⟩).elim
      · exact eq
      · exact (no ⟨_, Nat.sub_pos_of_lt gt, smul_diff (Nat.le_of_lt gt) e.symm⟩).elim
    have h := le_of_inj (finDom _) D f hf
    rw [fin_card] at h
    omega
  obtain ⟨a,ha⟩ := ex
  obtain ⟨m,⟨hm,hx⟩,hmin⟩ := least (f := fun n : Nat => 0 < n ∧ n • x = 0) a ha
  refine ⟨m,hm,fun t => ⟨?_,?_⟩⟩
  · intro ht
    apply Nat.dvd_of_mod_eq_zero
    have hr : (t%m) • x = 0 := by
      have e := congrArg (fun k : Nat => k • x) (Nat.mod_add_div t m)
      change (t%m + m*(t/m)) • x = t • x at e
      rw [NatModule.add_nsmul, Nat.mul_comm m, NatModule.mul_nsmul, hx, NatModule.nsmul_zero,
        AddCommMonoid.add_zero, ht] at e
      exact e
    by_cases h0 : 0 < t%m
    · exact (Nat.not_le.mpr (Nat.mod_lt _ hm) (hmin _ ⟨h0,hr⟩)).elim
    · omega
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm, NatModule.mul_nsmul, hx, NatModule.nsmul_zero]

variable {x : A} {m : Nat}

theorem IsOrd.kill (h : IsOrd x m) : m • x = 0 :=
  (h.2 _).mpr (Nat.dvd_refl _)

theorem IsOrd.residue (h : IsOrd x m) (t : Nat) : (t%m) • x = t • x := by
  have e : (t%m + m*(t/m)) • x = t • x := congrArg (fun k : Nat => k • x) (Nat.mod_add_div t m)
  rw [NatModule.add_nsmul, Nat.mul_comm m, NatModule.mul_nsmul, h.kill, NatModule.nsmul_zero,
      AddCommMonoid.add_zero] at e
  exact e

def cyc (x y : A) := ∃ i : Nat, i • x = y

theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) where
  zero := ⟨0,NatModule.zero_nsmul _⟩
  plus := by
    rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j,NatModule.add_nsmul _ _ _⟩
  neg := by
    rintro a ⟨i,rfl⟩
    refine ⟨m-i%m, ?_⟩
    have e : (m-i%m) • x + i • x = 0 := by
      conv => lhs; rhs; rw [← h.residue i]
      rw [← NatModule.add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt i h.1)), h.kill]
    grind -abstractProof

def cycPt (D : Domain A) (x : A) : Point A :=
  ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩

theorem self_cyc (x : A) : cyc x x := ⟨1,NatModule.one_nsmul _⟩

theorem IsOrd.injective (h : IsOrd x m) {i j : Nat} (hi : i < m) (hj : j < m)
    (e : i • x = j • x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have hd := (h.2 _).mp (smul_diff (Nat.le_of_lt lt) e)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) hd
    omega
  · exact eq
  · have hd := (h.2 _).mp (smul_diff (Nat.le_of_lt gt) e.symm)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) hd
    omega

theorem IsOrd.card (h : IsOrd x m) (D : Domain A) : sz D (cyc x) = m := by
  let f : Fin m → A := fun i => i.val • x
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (h.injective i.isLt j.isLt e)
  have he := sz_inj (finDom m) D f (fun _ => True) (fun _ _ _ _ e => hi e)
  rw [sz_full, fin_card] at he
  refine Eq.trans ?_ he.symm
  apply congrArg (sz D)
  funext y
  apply propext
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,Nat.mod_lt i h.1⟩,trivial,h.residue i⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.val,rfl⟩

theorem size_sub {s t : Point A} (D : Domain A) (h : ∀ a, s.val a → t.val a) :
    size D t = size D s * sz (spaces D s) (fun q => ∃ a, t.val a ∧ s.property.coset a = q) := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  rintro q ⟨b,hb,rfl⟩
  have e : (fun a => t.val a ∧ s.property.coset a = s.property.coset b) =
      (fun a => s.property.coset a = s.property.coset b) := by
    funext a
    apply propext
    refine ⟨And.right, fun he => ⟨?_,he⟩⟩
    simpa only [AddCommGroup.sub_add_cancel] using
      t.property.plus (h _ ((s.property.coset_eq_iff _ _).mp he)) hb
  rw [e]
  exact fiber_card D s _

theorem ord_dvd (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x m) :
    m ∣ size D s := by
  have hi : ∀ a, (cycPt D x).val a → s.val a := by
    rintro _ ⟨i,rfl⟩
    exact s.property.nat_mem _ hx
  have hh := size_sub D hi
  rw [show size D (cycPt D x) = m from h.card D] at hh
  exact ⟨_,hh⟩

theorem killed (D : Domain A) (s : Point A) (hx : s.val x) : size D s • x = 0 := by
  obtain ⟨m,h⟩ := has_order D x
  exact (h.2 _).mpr (ord_dvd D s hx h)

theorem all_killed (D : Domain A) (x : A) : D.card • x = 0 := by
  rw [← top_size]
  exact killed D (top A) trivial


theorem IsOrd.nonzero (h : IsOrd x m) (hm : 1 < m) : x ≠ 0 := by
  intro hz
  have hd := (h.2 1).mp (by rw [NatModule.one_nsmul,hz])
  exact Nat.not_le.mpr hm (Nat.le_of_dvd (by decide) hd)

theorem IsOrd.gt_one (h : IsOrd x m) (hx : x ≠ 0) : 1 < m := by
  have h0 := h.1
  by_cases he : m = 1
  · have hz := h.kill
    rw [he, NatModule.one_nsmul] at hz
    contradiction
  · omega

theorem IsOrd.factor (h : IsOrd x m) {a b : Nat} (he : m = a*b) : IsOrd (a • x) b := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨b, he⟩ h.1
  refine ⟨Nat.pos_of_dvd_of_pos ⟨a, by rw [he, Nat.mul_comm]⟩ h.1, fun t => ?_⟩
  rw [← NatModule.mul_nsmul, h.2, he, Nat.mul_comm t, Nat.mul_dvd_mul_iff_left ha]

theorem smul_coset (s : Point A) (r : Nat) (x : A) :
    s.property.coset (r • x) = r • s.property.coset x := by
  induction r with
  | zero => rw [NatModule.zero_nsmul, NatModule.zero_nsmul]; rfl
  | succ r ih =>
    rw [NatModule.add_one_nsmul, NatModule.add_one_nsmul, ← ih]
    rfl

theorem coset_zero_of_mem (s : Point A) (x : A) (h : s.val x) : s.property.coset x = 0 :=
  (zero_iff s x).mpr h

theorem lifted_kill (s : Point A) (r : Nat) (x : A) :
    r • s.property.coset x = 0 ↔ s.val (r • x) := by
  rw [← smul_coset, zero_iff]

theorem pull_size (D : Domain A) (s : Point A) (u : Point (Space s)) :
    sz D (fun x => u.val (s.property.coset x)) = size D s * size (spaces D s) u := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun _ hx => hx)
  intro b hb
  have he : (fun x => u.val (s.property.coset x) ∧ s.property.coset x = b) =
      (fun x => s.property.coset x = b) := by
    funext x
    exact propext ⟨And.right, fun h => ⟨by rw [h]; exact hb,h⟩⟩
  rw [he]
  exact fiber_card D s _

def pull (s : Point A) (u : Point (Space s)) : Point A :=
  ⟨fun x => u.val (s.property.coset x),
    ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩

def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p

theorem prime_factor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  obtain ⟨p,⟨hp,hd⟩,hmin⟩ := least (f := fun a => 1 < a ∧ a ∣ n) n ⟨hn,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,fun a ha => ?_⟩,hd⟩
  have hl := Nat.le_of_dvd (by omega) ha
  have hp' := Nat.pos_of_dvd_of_pos ha (by omega)
  by_cases h : 1 < a
  · exact Or.inr (Nat.le_antisymm hl (hmin a ⟨h,Nat.dvd_trans ha hd⟩))
  · omega

theorem Prime.coprime {p r : Nat} (hp : Prime p) (hr : ¬ p ∣ r) : p.Coprime r := by
  rcases hp.2 _ (Nat.gcd_dvd_left p r) with h|h
  · exact h
  · exact (hr (h ▸ Nat.gcd_dvd_right p r : p ∣ r)).elim

theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro a h
  have hp := Nat.pos_of_dvd_of_pos h (by decide)
  have hl := Nat.le_of_dvd (by decide) h
  omega

theorem lt_factor {a b c : Nat} (ha : 1 < a) (hc : 0 < c) (he : c = a*b) : b < c := by
  have hb : 0 < b := Nat.pos_of_dvd_of_pos ⟨a, by rw [he, Nat.mul_comm]⟩ hc
  rw [he]
  simpa using Nat.mul_lt_mul_of_pos_right ha hb

theorem prime_order {p : Nat} (D : Domain A) (hp : Prime p) (hx : x ≠ 0)
    (hk : p • x = 0) : IsOrd x p := by
  obtain ⟨m,h⟩ := has_order D x
  have hm := h.gt_one hx
  rcases hp.2 m ((h.2 _).mp hk) with he|he
  · omega
  · rwa [← he]

private theorem cauchy_aux {p : Nat} (hp : Prime p) (n : Nat) :
    ∀ {Y : Type} [IntModule Y] (D : Domain Y), D.card = n → p ∣ n → ∃ y : Y, IsOrd y p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y inst D hn hd
    have hpos : 0 < n := hn ▸ positive D 0
    have hnp := Nat.le_of_dvd hpos hd
    have ht := hp.1
    have ex : ∃ y : Y, y ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have e : (fun _ : Y => True) = (fun y => y = 0) := by
        funext y
        exact propext ⟨fun _ => Classical.byContradiction (fun hy => no ⟨y,hy⟩),fun _ => trivial⟩
      have hh : D.card = 1 := by rw [← sz_full, e, sz_one]
      omega
    obtain ⟨x,hx⟩ := ex
    obtain ⟨m,hm⟩ := has_order D x
    by_cases hpm : p ∣ m
    · exact ⟨_,hm.factor (Nat.div_mul_cancel hpm).symm⟩
    let s := cycPt D x
    have eq : n = m * (spaces D s).card := by
      rw [← hn, lagrange D s (spaces D s), ← hm.card D]
      rfl
    have hq : p ∣ (spaces D s).card := (hp.coprime hpm).dvd_of_dvd_mul_left (eq ▸ hd)
    obtain ⟨q,hord⟩ := ih _ (lt_factor (hm.gt_one hx) hpos eq) (spaces D s) rfl hq
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    change IsOrd (s.property.coset a) p at hord
    have hnz : m • a ≠ 0 := by
      intro h
      apply hpm
      apply (hord.2 _).mp
      rw [← smul_coset, h]
      rfl
    have hs : s.val (p • a) := (lifted_kill s _ a).mp hord.kill
    have hk := killed D s hs
    rw [show size D s = m from hm.card D, ← NatModule.mul_nsmul, Nat.mul_comm,
      NatModule.mul_nsmul] at hk
    exact ⟨_,prime_order D hp hnz hk⟩

theorem cauchy (D : Domain A) {p : Nat} (hp : Prime p) (hd : p ∣ D.card) :
    ∃ x : A, IsOrd x p := cauchy_aux hp _ D rfl hd

private theorem existence_aux (n : Nat) :
    ∀ {Y : Type} [IntModule Y] (D : Domain Y), n ∣ D.card → ∃ s : Point Y, size D s = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y inst D hd
    have hn := Nat.pos_of_dvd_of_pos hd (positive D 0)
    by_cases h : n = 1
    · rw [h]
      exact ⟨_, bot_size D⟩
    obtain ⟨p,hp,hdp⟩ := prime_factor (by omega : 1 < n)
    obtain ⟨x,hx⟩ := cauchy D hp (Nat.dvd_trans hdp hd)
    let s := cycPt D x
    have eq := lagrange D s (spaces D s)
    have hs : D.sum (ind s.val) = p := hx.card D
    rw [hs] at eq
    obtain ⟨b,he⟩ := hdp
    have hp' := hp.1
    have hb : b ∣ (spaces D s).card := by
      apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p)
      rwa [← he, ← eq]
    obtain ⟨u,hu⟩ := ih b (lt_factor hp.1 hn he) (spaces D s) hb
    refine ⟨pull s u, ?_⟩
    change sz D (fun a => u.val (s.property.coset a)) = _
    rw [pull_size, hu, show size D s = p from hs, ← he]

theorem k_pos (D : Domain A) {q : Nat} (h : q ∣ D.card) : 0 < k D q :=
  sz_iff.mpr (existence_aux q D h)


theorem zero_coprime {d e : Nat} (D : Domain A) (hd : d • x = 0) (he : e • x = 0)
    (h : d.Coprime e) : x = 0 := by
  obtain ⟨r,hr⟩ := has_order D x
  have hdv := (hr.2 d).mp hd
  have he' := (hr.2 e).mp he
  have hone := Nat.dvd_gcd hdv he'
  rw [h.gcd_eq_one] at hone
  simpa only [NatModule.one_nsmul] using (hr.2 _).mpr hone

theorem unique_hall (D : Domain A) {d l : Nat} (h : D.card = d*l)
    (hc : d.Coprime l) : k D d = 1 := by
  obtain ⟨t,ht⟩ := sz_iff.mp (k_pos D (show d ∣ D.card from ⟨_,h⟩))
  apply sz_unique t ht
  intro s hs
  have hh : (spaces D t).card = l := by
    rw [space_size, ht, h, Nat.mul_div_cancel_left _ (ht ▸ size_pos D t)]
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (hs.trans ht.symm)
  intro a ha
  apply (zero_iff t _).mp
  apply zero_coprime (spaces D t) (d := d) (e := l) _ _ hc
  · rw [← smul_coset, ← hs, killed D s ha]
    rfl
  · rw [← hh]
    exact all_killed _ _

theorem two_part {n : Nat} (hn : 0 < n) : ∃ r l : Nat, n = 2^r*l ∧ ¬ 2 ∣ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨b,hb⟩ := he
      obtain ⟨r,l,h,hlo⟩ := ih b (by omega) (by omega)
      exact ⟨r+1,l,by rw [hb,h,Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc],hlo⟩
    · exact ⟨0,n,by simp,he⟩

theorem even_count (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) {t l : Nat} (he : E.card = 2^(t+1)*l) (hl : ¬ 2 ∣ l) :
    counts D z (2^(t+2)) = 1 + 2*l*k E (2^t) := by
  have hd : D.card = 2^(t+2)*l := by
    rw [quotient_card D E p hz, he, Nat.pow_succ _ (t+1)]
    ac_rfl
  have hq := unique_hall D hd ((prime_two.coprime hl).pow_left _)
  have h4 : 2^(t+2) = 4*2^t := by rw [Nat.pow_add,Nat.mul_comm]
  have h2 : E.card = 2*l*2^t := by rw [he, Nat.pow_succ]; ac_rfl
  rw [count_order D E p hz, hq, h4, ite_eq_left (Nat.dvd_mul_right 4 (2^t)),
    Nat.mul_div_cancel_left _ (by decide), h2, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem even_excluded (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (he : 2 ∣ E.card) : ¬ passes (doubleDom D).card (counts D z) := by
  obtain ⟨r,l,h,hl⟩ := two_part (positive E 0)
  cases r with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h
    exact (hl (h ▸ he)).elim
  | succ t =>
    have hg : (doubleDom D).card = 4 * (2^(t+1)*l) := by
      rw [group_order, quotient_card D E p hz, h]; omega
    have hpos := positive E 0
    have hlp : 0 < l := Nat.pos_of_dvd_of_pos ⟨_,by rw [h,Nat.mul_comm]⟩ hpos
    have hd : 2^t ∣ E.card := by
      rw [h, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    rw [hg]
    exact even_fails hlp (k_pos E hd) (even_count D E p hz h hl)

theorem smul_sub (i : Nat) (x y : A) : i • (x-y) = i • x - i • y := by
  simp only [← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_sub]

theorem map_smul (p : Projection z B) (i : Nat) (x : A) : p.map (i • x) = i • p.map x := by
  induction i with
  | zero => rw [NatModule.zero_nsmul, p.map_zero, NatModule.zero_nsmul]
  | succ i ih => rw [NatModule.add_one_nsmul, p.plus, ih, NatModule.add_one_nsmul]

theorem square_order (D : Domain A) (hz : z ≠ 0) (hz2 : z+z=0) : IsOrd z 2 := by
  apply prime_order D prime_two hz
  rw [show (2 : Nat)=1+1 from rfl, NatModule.add_nsmul, NatModule.one_nsmul,hz2]

def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩

def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩

omit [IntModule B] in
theorem odd_smul (D : Domain A) (E : Domain B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) : E.card • z = z := by
  have hmod : E.card % 2 = 1 := by omega
  rw [← (square_order D hz hz2).residue E.card, hmod, NatModule.one_nsmul]

theorem odd_image (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) :
    img p (oddPre E p s) = s := by
  apply Subtype.ext
  funext b
  apply propext
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    exact hx
  · intro hb
    obtain ⟨x,rfl⟩ := p.surj b
    have h0 : p.map (E.card • x) = 0 := by rw [map_smul, all_killed E]
    rcases (p.kernel _).mp h0 with h|h
    · exact ⟨x,⟨hb,h⟩,rfl⟩
    · have hmap : p.map (x+z) = p.map x := by rw [p.plus, p.map_z, AddCommMonoid.add_zero]
      exact ⟨x+z,⟨hmap.symm ▸ hb, by rw [NatModule.nsmul_add, h, odd_smul D E hz hz2 ho, hz2]⟩,
        hmap⟩

theorem img_card (D : Domain A) (E : Domain B) (p : Projection z B)
    (u : Point A) (hu : ¬u.val z) : size D u = size E (img p u) := by
  apply sz_inj D E p.map
  intro x y hx hy he
  have hk := (p.kernel (x-y)).mp (by rw [p.map_minus, he, AddCommGroup.sub_self])
  rcases hk with h|h
  · grind -abstractProof
  · exact (hu (h ▸ u.property.minus hx hy)).elim

theorem odd_pre_size (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) :
    size D (oddPre E p s) = size E s := by
  have h : ¬(oddPre E p s).val z := by
    rintro ⟨_,he⟩
    exact hz ((odd_smul D E hz hz2 ho).symm.trans he)
  rw [img_card D E p _ h, odd_image D E p hz hz2 ho]

theorem pre_size (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : Point B) : size D (prept p s) = 2 * size E s :=
  pre_card D E p hz s.val

theorem pre_image_eq (p : Projection z B) (s : Point B) :
    img p (prept p s) = s := Subtype.ext (p.image_pre _)

theorem even_inner (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (ho : ¬ 2 ∣ E.card) (d : Nat) : k D (2*d) = k E d := by
  apply match_sel (points D) (points E) (fun x y => size E y = d ∧ prept p y = x)
  · rintro _ y ⟨hy,rfl⟩
    exact ⟨by rw [pre_size D E p hz, hy],hy⟩
  · intro x hx
    have h : x.val z := by
      apply Classical.byContradiction
      intro hn
      have hdiv := size_dvd E (img p x)
      rw [← img_card D E p x hn, hx] at hdiv
      exact ho (Nat.dvd_trans (Nat.dvd_mul_right _ _) hdiv)
    have eq : prept p (img p x) = x := Subtype.ext (p.pre_image x.property h)
    have hs := pre_size D E p hz (img p x)
    rw [eq,hx] at hs
    refine ⟨img p x, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact pre_image_eq _ _
    · rintro rfl
      exact ⟨by omega, eq⟩
  · intro y hy
    exact ⟨prept p y, fun _ => and_iff_right hy⟩


theorem odd_inner (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) {d : Nat} (hd : d ∣ E.card) :
    k D d = k E d := by
  apply match_sel (points D) (points E) (fun x y => size E y = d ∧ oddPre E p y = x)
  · rintro _ y ⟨hy,rfl⟩
    exact ⟨by rw [odd_pre_size D E p hz hz2 ho, hy],hy⟩
  · intro x hx
    have hkill (a : A) (ha : x.val a) : E.card • a = 0 := by
      obtain ⟨t, ht⟩ := hd
      rw [ht, Nat.mul_comm, NatModule.mul_nsmul, ← hx, killed D x ha, NatModule.nsmul_zero]
    have hn : ¬ x.val z := fun h => hz ((odd_smul D E hz hz2 ho).symm.trans (hkill z h))
    have hs : size E (img p x) = d := (img_card D E p x hn).symm.trans hx
    have eq : oddPre E p (img p x) = x := by
      symm
      apply Subtype.ext
      apply eq_of_incl (d := D)
      · intro a ha
        exact ⟨⟨a,ha,rfl⟩,hkill a ha⟩
      · exact hx.trans ((odd_pre_size D E p hz hz2 ho _).trans hs).symm
    refine ⟨img p x, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact odd_image D E p hz hz2 ho _
    · rintro rfl
      exact ⟨hs,eq⟩
  · intro y hy
    exact ⟨oddPre E p y, fun _ => and_iff_right hy⟩

theorem order_divides (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) {q : Nat} (hq : 0 < counts D z q) :
    (q ∣ 2 * E.card) ∨ (4 ∣ q ∧ q/4 ∣ E.card) := by
  rw [count_order D E p hz] at hq
  by_cases h : 0 < k D q
  · exact Or.inl (quotient_card D E p hz ▸ k_dvd h)
  by_cases h4 : 4 ∣ q
  · refine Or.inr ⟨h4,k_dvd ?_⟩
    rw [ite_eq_left h4] at hq
    by_cases hx : k E (q/4) = 0
    · rw [hx, Nat.mul_zero] at hq
      omega
    · omega
  · rw [ite_eq_right h4] at hq
    omega

theorem histogram (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) :
    Histogram E.card (k E) (counts D z) where
  positive := fun _ hd => k_pos E hd
  row₁ := by
    intro d hd
    have h2 : ¬2 ∣ d := fun h => ho (Nat.dvd_trans h hd)
    rw [count_order D E p hz, odd_inner D E p hz hz2 ho hd,
      ite_eq_right (show ¬4 ∣ d by omega), Nat.add_zero]
  row₂ := by
    intro d hd
    have h2 : ¬2 ∣ d := fun h => ho (Nat.dvd_trans h hd)
    rw [count_order D E p hz, even_inner D E p hz ho,
      ite_eq_right (show ¬4 ∣ 2*d by omega), Nat.add_zero]
  row₄ := by
    intro d _
    have he : k D (4*d) = 0 := by
      by_cases h : k D (4*d) = 0
      · exact h
      have hd := k_dvd (by omega : 0 < k D (4*d))
      rw [quotient_card D E p hz] at hd
      have h4 := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
      omega
    rw [count_order D E p hz, he, Nat.zero_add,
      ite_eq_left (Nat.dvd_mul_right 4 d), Nat.mul_div_cancel_left _ (by decide)]
  support := by
    intro q hq
    rcases order_divides D E p hz hq with h|⟨h4,h⟩
    · by_cases he : 2 ∣ q
      · obtain ⟨d,rfl⟩ := he
        exact ⟨d, Nat.dvd_of_mul_dvd_mul_left (by decide) h, Or.inr (Or.inl rfl)⟩
      · exact ⟨q,(prime_two.coprime he).symm.dvd_of_dvd_mul_left h, Or.inl rfl⟩
    · exact ⟨q/4,h,Or.inr (Or.inr (by omega))⟩

/-- Structural divisibility test for the actual group, for either parity. -/
theorem reduction (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) :
    passes (doubleDom D).card (counts D z) ↔
      (¬ 2 ∣ E.card) ∧ ∀ d, d ∣ E.card → k E d ∣ 4*d := by
  by_cases ho : 2 ∣ E.card
  · exact iff_of_false (even_excluded D E p hz ho) (fun h => h.1 ho)
  · rw [and_iff_right ho, group_order, quotient_card D E p hz,
      show 2*(2*E.card) = 4 * E.card by omega]
    exact (histogram D E p hz hz2 ho).reduction (positive E 0)


/-! Count elements of prime order and of order nine. -/
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩

def tor (D : Domain A) (q : Nat) := size D (torsion A q)

theorem sz_remove (d : Domain X) {p q : X → Prop} (h : ∀ x, q x → p x) :
    sz d p = sz d q + sz d (fun x => p x ∧ ¬ q x) := by
  have e : p = (fun x => q x ∨ (p x ∧ ¬ q x)) := by
    funext x
    apply propext
    by_cases hh : q x
    · simp [hh,h _ hh]
    · simp [hh]
  conv => lhs; rw [e]
  exact sz_union (fun _ h1 h2 => h2.2 h1)

theorem cyc_eq_of_mem (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x (size D s)) :
    cycPt D x = s := by
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (h.card D)
  rintro _ ⟨i,rfl⟩
  exact s.property.nat_mem _ hx

theorem line_count (D : Domain A) {p : Nat} (hp : Prime p) :
    tor D p = 1 + (p-1) * k D p := by
  have ht := hp.1
  change sz D (fun x => p • x = 0) = _
  rw [sz_remove (q := fun x => x = 0) D (by rintro x rfl; exact NatModule.nsmul_zero _),
    sz_one]
  apply congrArg (1 + ·)
  apply uniform_fibers D (points D) (cycPt D) _ (fun s => size D s = p)
  · rintro x ⟨hx,hn⟩
    exact (prime_order D hp hn hx).card D
  · intro s hs
    have e : (fun x => (p • x = 0 ∧ x ≠ 0) ∧ cycPt D x = s) =
        (fun x => s.val x ∧ ¬x = 0) := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨_,hx⟩,rfl⟩
        exact ⟨self_cyc x,hx⟩
      · rintro ⟨hx,hn⟩
        have hk := killed D s hx
        rw [hs] at hk
        have ho := prime_order D hp hn hk
        exact ⟨⟨hk,hn⟩,cyc_eq_of_mem D s hx (hs.symm ▸ ho)⟩
    rw [e]
    have he := sz_remove D (p := s.val) (q := fun x => x = 0)
      (by rintro x rfl; exact s.property.zero)
    rw [sz_one] at he
    change sz D s.val = p at hs
    omega

theorem prime_three : Prime 3 := by
  refine ⟨by decide, ?_⟩
  intro a h
  have hp := Nat.pos_of_dvd_of_pos h (by decide)
  have hl := Nat.le_of_dvd (by decide) h
  by_cases he : a = 2
  · subst a
    omega
  · omega

def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d

theorem prime_necessary (D : Domain A) {p : Nat} (h3 : 3 ≤ p) (test : localTest D)
    (hp : Prime p) (hd : p ∣ D.card) :
    (k D p = 1 ∧ tor D p = p) ∨ (p = 3 ∧ k D p = 4 ∧ tor D p = 9) := by
  obtain ⟨x,hx⟩ := cauchy D hp hd
  have ht : p ∣ tor D p := ord_dvd D (torsion A p) hx.kill hx
  have he := line_count D hp
  have hpos := k_pos D hd
  have hp' := hp.1
  have hh : tor D p + (k D p - 1) = p * k D p := by
    rw [he, Nat.sub_mul]
    have := Nat.le_mul_of_pos_left (k D p) (by omega : 0 < p)
    omega
  have hdiv : p ∣ k D p - 1 :=
    (Nat.dvd_add_iff_right ht).mpr (by rw [hh]; exact Nat.dvd_mul_right _ _)
  have h4 : k D p ∣ 4 := by
    obtain ⟨a,ha⟩ := hdiv
    have e : k D p = 1+p*a := by omega
    have hc := Nat.dvd_mul_right_of_dvd (test p hd) a
    apply (Nat.dvd_add_iff_left hc).mpr
    rw [show 4 + 4*p*a = k D p * 4 by rw [e]; grind -abstractProof]
    exact Nat.dvd_mul_right _ _
  have hl := Nat.le_of_dvd (by decide : 0 < 4) h4
  by_cases h1 : k D p = 1
  · left
    exact ⟨h1,by rw [he,h1,Nat.mul_one]; omega⟩
  have hl' := Nat.le_of_dvd (by omega : 0 < k D p - 1) hdiv
  have h3' : p = 3 := by omega
  have h4' : k D p = 4 := by omega
  exact Or.inr ⟨h3',h4',by rw [he,h4',h3']⟩

theorem ord_nine (D : Domain A) (h : (9:Nat) • x = 0) (hn : (3:Nat) • x ≠ 0) :
    IsOrd x 9 := by
  obtain ⟨m, hm⟩ := has_order D x
  have hd := (hm.2 _).mp h
  have h3 : 3 ∣ m := by
    by_cases e : 3 ∣ m
    · exact e
    have he := ((prime_three.coprime e).symm.pow_right 2).eq_one_of_dvd hd
    exact (hn ((hm.2 _).mpr (by rw [he]; decide))).elim
  obtain ⟨a,rfl⟩ := h3
  have ha := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    (show 3*a ∣ 3*3 from hd)
  rcases prime_three.2 a ha with e|e
  · exact (hn ((hm.2 _).mpr (by rw [e]; decide))).elim
  · subst a
    exact hm

theorem non_elementary_nine (D : Domain A) (ht : tor D 3 = 9)
    {s : Point A} (hs : size D s = 9) (hn : s ≠ torsion A 3) :
    ∃ x, s.val x ∧ (3:Nat) • x ≠ 0 := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (hs.trans ht.symm)
  exact fun a ha => Classical.byContradiction (fun hz => h ⟨a,ha,hz⟩)

theorem nine_count (D : Domain A) (ht : tor D 3 = 9) :
    tor D 9 = 9 + 6 * (k D 9 - 1) := by
  let u := torsion A 3
  let q := fun s : Point A => size D s = 9
  have hh : sz (points D) (fun s => q s ∧ s ≠ u) = k D 9 - 1 := by
    have e := sz_remove (points D) (p := q) (q := fun s => s = u)
      (by rintro s rfl; exact ht)
    rw [sz_one] at e
    change _ = sz (points D) q - 1
    rw [e, Nat.add_sub_cancel_left]
  have hinc : ∀ a : A, (3:Nat) • a = 0 → (9:Nat) • a = 0 := by
    intro a ha
    rw [show (9:Nat)=3*3 from rfl,NatModule.mul_nsmul,ha,NatModule.nsmul_zero]
  change sz D (fun a => (9:Nat) • a = 0) = _
  rw [sz_remove D hinc, show sz D (fun a => (3:Nat) • a = 0) = 9 from ht, ← hh]
  apply congrArg (9 + ·)
  apply uniform_fibers D (points D) (cycPt D)
  · rintro x ⟨hx,hn⟩
    refine ⟨(ord_nine D hx hn).card D,?_⟩
    intro he
    have hx' : (cycPt D x).val x := self_cyc x
    rw [he] at hx'
    exact hn hx'
  · rintro s ⟨hs,hn⟩
    obtain ⟨x,hx,h3⟩ := non_elementary_nine D ht hs hn
    have h9 := killed D s hx
    change size D s = 9 at hs
    rw [hs] at h9
    have ho := ord_nine D h9 h3
    have he := cyc_eq_of_mem D s hx (hs.symm ▸ ho)
    have hc : (fun y => ((9:Nat) • y = 0 ∧ (3:Nat) • y ≠ 0) ∧ cycPt D y = s) =
        (fun y => s.val y ∧ ¬cyc ((3:Nat) • x) y) := by
      funext y
      apply propext
      constructor
      · rintro ⟨⟨_,hy⟩,rfl⟩
        refine ⟨self_cyc _,?_⟩
        rintro ⟨i,e⟩
        apply hy
        rw [←e,←NatModule.mul_nsmul,Nat.mul_comm 3 i,NatModule.mul_nsmul,
          ←NatModule.mul_nsmul 3 3,h9,NatModule.nsmul_zero]
      · rintro ⟨hy,ny⟩
        have h3y : (3:Nat) • y ≠ 0 := by
          intro eq
          rw [← he] at hy
          obtain ⟨i,rfl⟩ := hy
          rw [← NatModule.mul_nsmul] at eq
          have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
            (show 3*3 ∣ 3*i from (ho.2 _).mp eq)
          obtain ⟨j,rfl⟩ := hd
          exact ny ⟨j,by rw [← NatModule.mul_nsmul, Nat.mul_comm]⟩
        have h9y := killed D s hy
        rw [hs] at h9y
        exact ⟨⟨h9y,h3y⟩,cyc_eq_of_mem D s hy (hs.symm ▸ ord_nine D h9y h3y)⟩
    rw [hc]
    have he' := sz_remove D (p := s.val) (q := cyc ((3:Nat) • x)) (by
      rintro _ ⟨i,rfl⟩
      exact s.property.nat_mem _ (s.property.nat_mem _ hx))
    rw [show sz D s.val = 9 from hs, (ho.factor (show 9=3*3 from rfl)).card D] at he'
    omega


/-! Cyclic factors via an element of maximal order. -/
theorem extract {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    ∃ t l : Nat, n = p^t*l ∧ ¬p ∣ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : p ∣ n
    · obtain ⟨b,hb⟩ := he
      have hb' : 0 < b := Nat.pos_of_dvd_of_pos ⟨_,by rw [hb,Nat.mul_comm]⟩ hn
      obtain ⟨r,l,h,hlo⟩ := ih b (lt_factor hp.1 hn hb) hb'
      exact ⟨r+1,l,by rw [hb,h,Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc],hlo⟩
    · exact ⟨0,n,by simp,he⟩

theorem IsOrd.coprime_sum {y : A} {n : Nat} (D : Domain A) (hx : IsOrd x m)
    (hy : IsOrd y n) (hc : m.Coprime n) : IsOrd (x+y) (m*n) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,fun t => ?_⟩
  rw [NatModule.nsmul_add]
  constructor
  · intro h
    have he : t • x = -(t • y) := by grind -abstractProof
    have hk : n • (t • x) = 0 := by
      rw [he, ← IntModule.zsmul_natCast_eq_nsmul n, IntModule.zsmul_neg,
        IntModule.zsmul_natCast_eq_nsmul, ← NatModule.mul_nsmul, Nat.mul_comm,
        NatModule.mul_nsmul, hy.kill, NatModule.nsmul_zero]
      grind -abstractProof
    have hm : m • (t • x) = 0 := by
      rw [← NatModule.mul_nsmul, Nat.mul_comm, NatModule.mul_nsmul, hx.kill, NatModule.nsmul_zero]
    have ht := zero_coprime D hm hk hc
    rw [ht, AddCommMonoid.zero_add] at h
    exact hc.mul_dvd_of_dvd_of_dvd ((hx.2 t).mp ht) ((hy.2 t).mp h)
  · intro h
    rw [(hx.2 t).mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) h),
      (hy.2 t).mpr (Nat.dvd_trans (Nat.dvd_mul_left _ _) h), AddCommMonoid.zero_add]

theorem power_order {p i : Nat} (D : Domain A) (hp : Prime p)
    (h : IsOrd (p^i • x) p) : IsOrd x (p^(i+1)) := by
  obtain ⟨n,hn⟩ := has_order D x
  have hp' := hp.1
  have hd : n ∣ p^(i+1) := (hn.2 _).mp (by
    rw [Nat.pow_succ, Nat.mul_comm, NatModule.mul_nsmul, h.kill])
  obtain ⟨k,hk⟩ := hd
  have he : ¬ p ∣ k := by
    rintro ⟨v,rfl⟩
    have eq : p^i = n*v := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
      rw [Nat.mul_comm _ (p^i), ← Nat.pow_succ, hk]
      ac_rfl
    exact h.nonzero hp.1 ((hn.2 _).mpr ⟨_,eq⟩)
  have hc := ((hp.coprime he).symm.pow_right (i+1)).eq_one_of_dvd (show k ∣ p^(i+1) from
    ⟨n, by rw [hk, Nat.mul_comm]⟩)
  rw [hc, Nat.mul_one] at hk
  rwa [hk]

theorem largest (D : Domain A) :
    ∃ (x : A) (m : Nat), IsOrd x m ∧ ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m := by
  let f := fun t => ∃ (y : A) (n : Nat), IsOrd y n ∧ t = D.card - n
  obtain ⟨r,hr⟩ := has_order D 0
  obtain ⟨a,⟨x,m,hx,he⟩,hmin⟩ := least (f := f) _ ⟨0,r,hr,rfl⟩
  refine ⟨x,m,hx,fun y n hy => ?_⟩
  have hle := hmin _ ⟨y,n,hy,rfl⟩
  have hl := sz_le D (cyc y)
  rw [hy.card] at hl
  omega

theorem maximal_kills (D : Domain A) (hx : IsOrd x m)
    (maximal : ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m) (y : A) : m • y = 0 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨n,hy⟩ := has_order D (m • y)
  obtain ⟨p,hp,hd⟩ := prime_factor (hy.gt_one hn)
  obtain ⟨a,ha⟩ := hd
  have hz := hy.factor (show n = a*p by rw [ha,Nat.mul_comm])
  obtain ⟨i,l,he,hl⟩ := extract hp hx.1
  have hs : IsOrd (p^i • (l • (a • y))) p := by
    rw [← NatModule.mul_nsmul, ← he, ← NatModule.mul_nsmul, Nat.mul_comm m a,
      NatModule.mul_nsmul]
    exact hz
  have ht := IsOrd.coprime_sum D (power_order D hp hs) (hx.factor he)
    ((hp.coprime hl).pow_left _)
  have hl' := maximal _ _ ht
  have hp' := hp.1
  rw [Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc, ← he] at hl'
  have hl'' := Nat.mul_lt_mul_of_pos_right hp' hx.1
  omega

def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0

theorem exponent (D : Domain A) : ∃ (x : A) (m : Nat), Maximal x m := by
  obtain ⟨x,m,hx,hm⟩ := largest D
  exact ⟨x,m,hx,maximal_kills D hx hm⟩

theorem Maximal.quotient_killed (D : Domain A) (h : Maximal x m)
    (q : Space (cycPt D x)) : m • q = 0 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  change m • (cycPt D x).property.coset a = 0
  rw [← smul_coset,h.2]
  rfl

theorem factor_criterion (hx : IsOrd x m) {d a : Nat} (he : m = d*a)
    (j : Nat) : d • (j • x) = 0 ↔ a ∣ j := by
  have hd := Nat.pos_of_dvd_of_pos ⟨a,he⟩ hx.1
  rw [← NatModule.mul_nsmul,hx.2,he,Nat.mul_dvd_mul_iff_left hd]

theorem cyc_torsion (D : Domain A) (hx : IsOrd x m) {d : Nat} (hd : d ∣ m) :
    sz D (fun y => cyc x y ∧ d • y = 0) = d := by
  obtain ⟨a,he⟩ := hd
  have ha := hx.factor (show m=a*d by rw [he,Nat.mul_comm])
  rw [show (fun y => cyc x y ∧ d • y = 0) = cyc (a • x) from ?_]
  · exact ha.card D
  funext y
  apply propext
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    obtain ⟨i,rfl⟩ := (factor_criterion hx he j).mp hj
    exact ⟨i,by rw [←NatModule.mul_nsmul,Nat.mul_comm]⟩
  · rintro ⟨i,rfl⟩
    rw [←NatModule.mul_nsmul,Nat.mul_comm i a]
    exact ⟨⟨_,rfl⟩,(factor_criterion hx he _).mpr (Nat.dvd_mul_right _ _)⟩

theorem Maximal.lift (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m)
    (q : Space (cycPt D x)) (hq : d • q = 0) :
    ∃ y : A, d • y = 0 ∧ (cycPt D x).property.coset y = q := by
  let s := cycPt D x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  obtain ⟨j,hj⟩ := (lifted_kill s d y).mp hq
  obtain ⟨a,he⟩ := hd
  have ha : a • (j • x) = 0 := by
    rw [hj,←NatModule.mul_nsmul,Nat.mul_comm a d, ←he,h.2]
  obtain ⟨i,rfl⟩ := (factor_criterion h.1 (show m=a*d by rw [he,Nat.mul_comm]) j).mp ha
  refine ⟨y-i • x,?_,?_⟩
  · rw [smul_sub,←NatModule.mul_nsmul,hj,AddCommGroup.sub_self]
  · change s.property.coset (y-i • x) = s.property.coset y
    rw [s.property.coset_eq_iff,show y-i • x-y = -(i • x) by grind -abstractProof]
    exact s.property.neg (show cyc x (i • x) from ⟨_,rfl⟩)


def meet (s t : Point A) : Point A :=
  ⟨fun a => s.val a ∧ t.val a,
   ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1,
      t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩

def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩

theorem push_size (D : Domain A) (s t : Point A) :
    size D t = size D (meet s t) * size (spaces D s) (push s t) := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  rintro q ⟨a,ha,rfl⟩
  unfold size sz
  rw [← D.translate (ind (meet s t).val) (-a)]
  apply D.congr
  intro b
  have e : t.val b ∧ s.property.coset b = s.property.coset a ↔ (meet s t).val (b + -a) := by
    rw [s.property.coset_eq_iff,←AddCommGroup.sub_eq_add_neg]
    exact ⟨fun h => ⟨h.2,t.property.minus h.1 ha⟩,
      fun h => ⟨by simpa only [AddCommGroup.sub_add_cancel] using t.property.plus h.2 ha,h.1⟩⟩
  by_cases h : t.val b ∧ s.property.coset b = s.property.coset a
  · simp [ind,h,e.mp h]
  · simp only [ind,ite_eq_right h,ite_eq_right (mt e.mpr h)]

theorem Maximal.tor_eq (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m) :
    tor D d = d * tor (spaces D (cycPt D x)) d := by
  let s := cycPt D x
  have e : push s (torsion A d) = torsion (Space s) d := by
    apply Subtype.ext
    funext q
    apply propext
    constructor
    · rintro ⟨a,ha,rfl⟩
      change d • s.property.coset a = 0
      rw [← smul_coset,show d • a = 0 from ha]
      rfl
    · exact h.lift D hd q
  unfold tor
  rw [push_size D s (torsion A d), e, show size D (meet s (torsion A d)) = d
      from cyc_torsion D h.1 hd]

theorem tor_div {r d : Nat} (D : Domain A) (hd : r ∣ d) :
    tor D r ∣ tor D d := by
  have hi : ∀ a, (torsion A r).val a → (torsion A d).val a := by
    intro a ha
    obtain ⟨i,rfl⟩ := hd
    change (r*i) • a = 0
    rw [Nat.mul_comm,NatModule.mul_nsmul,show r • a = 0 from ha,NatModule.nsmul_zero]
  exact ⟨_, size_sub D hi⟩

theorem nine_bound (D : Domain A) (test : localTest D) (ht : tor D 3 = 9) :
    tor D 9 ≤ 27 := by
  have hd : 9 ∣ D.card := ht ▸ size_dvd D (torsion A 3)
  have hdiv := test 9 hd
  have h9 := nine_count D ht
  have hd' := tor_div D (by decide : 3 ∣ 9)
  rw [ht] at hd'
  have hk := k_pos D hd
  have h3 : ¬ 3 ∣ k D 9 := by omega
  have h4 : k D 9 ∣ 4 := ((prime_three.coprime h3).symm.pow_right 2).dvd_of_dvd_mul_right hdiv
  have hl := Nat.le_of_dvd (by decide : 0 < 4) h4
  omega

theorem Maximal.prime_factor (D : Domain A) (h : Maximal x m)
    (ho : tor D 2 = 2)
    (test : localTest D) {p : Nat} (hp : Prime p)
    (hd : p ∣ (spaces D (cycPt D x)).card) :
    p = 3 ∧ 3 ∣ m ∧ tor D 3 = 9 ∧ tor (spaces D (cycPt D x)) 3 = 3 := by
  let s := cycPt D x
  let Q := spaces D s
  obtain ⟨y,hy⟩ := cauchy Q hp hd
  have hm : p ∣ m := (hy.2 _).mp (h.quotient_killed D y)
  have hd' := Nat.dvd_trans hm ((h.1.2 _).mp (all_killed D x))
  have ht : p ∣ tor Q p := ord_dvd Q (torsion _ p) hy.kill hy
  have hl := Nat.le_of_dvd (show 0 < tor Q p from size_pos Q _) ht
  have he : tor D p = p*tor Q p := h.tor_eq D hm
  have hp' := hp.1
  have hlt : p < tor D p := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < tor Q p) (by omega : 0 < p)
  have h2 : p ≠ 2 := by
    intro eq
    rw [eq] at hlt
    omega
  rcases prime_necessary D (by omega : 3 ≤ p) test hp hd' with he' | ⟨rfl,_,ht'⟩
  · exact (Nat.ne_of_lt hlt he'.2.symm).elim
  · exact ⟨rfl, hm, ht',by change tor Q 3 = 3; omega⟩


theorem Maximal.index (D : Domain A) (h : Maximal x m)
    (ho : tor D 2 = 2) (test : localTest D) :
    (spaces D (cycPt D x)).card = 1 ∨
    ((spaces D (cycPt D x)).card = 3 ∧ 3 ∣ m) := by
  let s := cycPt D x
  let Q := spaces D s
  have hq : 0 < Q.card := positive Q 0
  by_cases h1 : Q.card = 1
  · exact Or.inl h1
  obtain ⟨p,hp,hd⟩ := Dicyclic.OrderTypes.prime_factor (by omega : 1 < Q.card)
  obtain ⟨rfl,hm,ht,htq⟩ := h.prime_factor D ho test hp hd
  obtain ⟨a,ha⟩ := hd
  by_cases h2 : a = 1
  · exact Or.inr ⟨by change Q.card = 3; omega,hm⟩
  obtain ⟨p,hp,hd⟩ := Dicyclic.OrderTypes.prime_factor (by omega : 1 < a)
  have hd' : p ∣ Q.card := Nat.dvd_trans hd ⟨3,by rw [ha,Nat.mul_comm]⟩
  obtain ⟨rfl,_⟩ := h.prime_factor D ho test hp hd'
  obtain ⟨b,rfl⟩ := hd
  have h9 : 9 ∣ Q.card := ⟨b,by omega⟩
  obtain ⟨t,hsize⟩ := sz_iff.mp (k_pos Q h9)
  have hinc : ∃ y, t.val y ∧ (3:Nat) • y ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have le : size Q t ≤ tor Q 3 := sz_mono (d := Q) (p := t.val) (q := (torsion _ 3).val)
      (fun y hy => Classical.byContradiction fun hn => no ⟨y,hy,hn⟩)
    change tor Q 3 = 3 at htq
    omega
  obtain ⟨y,hy,hn⟩ := hinc
  have hkill := killed Q t hy
  rw [hsize] at hkill
  have h9m : 9 ∣ m := ((ord_nine Q hkill hn).2 _).mp (h.quotient_killed D y)
  have le : 9 ≤ tor Q 9 := by
    rw [← hsize]
    change size Q t ≤ size Q (torsion _ (size Q t))
    exact sz_mono (p := t.val) (q := (torsion _ (size Q t)).val)
      (fun _ hy => killed Q t hy)
  have eq : tor D 9 = 9 * tor Q 9 := h.tor_eq D h9m
  have hh := nine_bound D test ht
  omega

def cyclicOrIndexThree (D : Domain A) :=
  (∃ x : A, IsOrd x D.card) ∨
  ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m

theorem necessary (D : Domain A) (ho : tor D 2 = 2) (test : localTest D) :
    cyclicOrIndexThree D := by
  obtain ⟨x,m,hx⟩ := exponent D
  have he := lagrange D (cycPt D x) (spaces D _)
  rw [show D.sum (ind (cycPt D x).val) = m from hx.1.card D] at he
  rcases hx.index D ho test with h1|⟨h3,hm⟩
  · rw [h1,Nat.mul_one] at he
    exact Or.inl ⟨x,he.symm ▸ hx.1⟩
  · rw [h3,Nat.mul_comm] at he
    exact Or.inr ⟨x,m,he,hm,hx.1⟩

theorem full_cyclic (D : Domain A) (hx : IsOrd x D.card) (a : A) : cyc x a := by
  have e := eq_of_incl (d := D) (p := cyc x) (q := fun _ => True)
    (fun _ _ => trivial) ((hx.card D).trans (sz_full D).symm)
  rw [e]
  trivial

theorem cyclic_count (D : Domain A) (hx : IsOrd x D.card) {d : Nat} (hd : d ∣ D.card) :
    k D d = 1 := by
  have ht := cyc_torsion D hx hd
  have e : (fun a => cyc x a ∧ d • a = 0) = (torsion A d).val := by
    funext a
    exact propext (and_iff_right (full_cyclic D hx a))
  rw [e] at ht
  apply sz_unique (torsion A d) ht
  intro t he
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (he.trans ht.symm)
  intro a ha
  change d • a = 0
  rw [← he]
  exact killed D t ha


theorem size_image_div (D : Domain A) (s t : Point A) :
    size (spaces D s) (push s t) ∣ (spaces D s).card :=
  size_dvd _ _

theorem third_index (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    (spaces D (cycPt D x)).card = 3 := by
  rw [space_size, show size D (cycPt D x) = m from hx.card D,
    hc, Nat.mul_div_cancel _ hx.1]

theorem small_torsion (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    tor D 3 ≤ 9 := by
  let s := cycPt D x
  let t := torsion A 3
  have hle : size (spaces D s) (push s t) ≤ 3 := by
    rw [← third_index D hx hc]
    exact sz_le _ _
  have hs : size D (meet s t) ≤ 3 := by
    by_cases h3 : 3 ∣ m
    · exact Nat.le_of_eq (cyc_torsion D hx h3)
    · have hi : ∀ a, (meet s t).val a → a = 0 := by
        rintro a ⟨⟨i,rfl⟩,ha⟩
        refine zero_coprime D (show (3:Nat) • (i • x) = 0 from ha) ?_ (prime_three.coprime h3)
        rw [←NatModule.mul_nsmul, Nat.mul_comm, NatModule.mul_nsmul, hx.kill, NatModule.nsmul_zero]
      have h := sz_mono (d := D) (q := fun a => a = 0) hi
      rw [sz_one] at h
      exact Nat.le_trans h (by decide)
  change size D t ≤ 9
  rw [push_size D s t]
  exact Nat.mul_le_mul hs hle

theorem three_count (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    k D 3 = 1 ∨ k D 3 = 4 := by
  obtain ⟨y,hy⟩ := cauchy D prime_three (show 3 ∣ D.card from ⟨_,hc⟩)
  have hd : 3 ∣ tor D 3 := ord_dvd D (torsion A 3) hy.kill hy
  have he := line_count D prime_three
  have hle := small_torsion D hx hc
  omega

theorem inside_cyclic (D : Domain A) (hx : IsOrd x m) (t : Point A)
    (hle : ∀ a, t.val a → cyc x a) :
    t = meet (cycPt D x) (torsion A (size D t)) := by
  have hd : size D t ∣ m := by
    rw [← hx.card D]
    exact ⟨_,size_sub (s := t) (t := cycPt D x) D hle⟩
  apply Subtype.ext
  exact eq_of_incl (d := D) (p := t.val)
    (q := (meet (cycPt D x) (torsion A (size D t))).val)
    (fun _ ha => ⟨hle _ ha,killed D t ha⟩) (cyc_torsion D hx hd).symm

theorem image_one (D : Domain A) (s t : Point A)
    (h : size (spaces D s) (push s t) = 1) :
    ∀ a, t.val a → s.val a := by
  intro a ha
  have hk := killed (spaces D s) (push s t)
    (show (push s t).val (s.property.coset a) from ⟨a,ha,rfl⟩)
  rw [h,NatModule.one_nsmul] at hk
  exact (zero_iff s a).mp hk

theorem prime_to_three (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {d : Nat} (hd : d ∣ D.card) (h3 : ¬3 ∣ d) : k D d = 1 := by
  let s := cycPt D x
  have hm : d ∣ m := (prime_three.coprime h3).symm.dvd_of_dvd_mul_left (hc ▸ hd)
  apply sz_unique (meet s (torsion A d)) (cyc_torsion D hx hm)
  intro t ht
  have hh : size (spaces D s) (push s t) = 1 := by
    have he : size (spaces D s) (push s t) ∣ 3 := by
      rw [← third_index D hx hc]
      exact size_image_div _ _ _
    rcases prime_three.2 _ he with h|h
    · exact h
    · have hh := push_size D s t
      rw [ht,h] at hh
      exact (h3 ⟨_,hh.trans (Nat.mul_comm _ _)⟩).elim
  have eq := inside_cyclic D hx t (image_one D s t hh)
  rw [ht] at eq
  exact eq

theorem contains_fixed (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {r : Nat} {t : Point A} (ht : size D t = 3*r) :
    ∀ a, (meet (cycPt D x) (torsion A r)).val a → t.val a := by
  let s := cycPt D x
  have he : size (spaces D s) (push s t) ∣ 3 := by
    rw [← third_index D hx hc]
    exact size_image_div _ _ _
  intro a ha
  rcases prime_three.2 _ he with h|h
  · have eq := inside_cyclic D hx t (image_one D s t h)
    rw [ht] at eq
    rw [eq]
    refine ⟨ha.1,?_⟩
    change (3*r) • a = 0
    rw [NatModule.mul_nsmul,show r • a = 0 from ha.2,NatModule.nsmul_zero]
  · have hh := push_size D s t
    rw [ht,h,Nat.mul_comm _ 3] at hh
    have eq := inside_cyclic D hx (meet s t) (fun a h => h.1)
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hh] at eq
    have hi : (meet s t).val a := by rw [eq]; exact ha
    exact hi.2

theorem pull_push (s t : Point A) (h : ∀ a, s.val a → t.val a) :
    pull s (push s t) = t := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b,hb,e⟩
    simpa only [AddCommGroup.sub_add_cancel] using
      t.property.plus (h _ ((s.property.coset_eq_iff _ _).mp e.symm)) hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem push_pull (s : Point A) (u : Point (Space s)) : push s (pull s u) = u := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact hb
  · intro ha
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    exact ⟨b,ha,rfl⟩

theorem quotient_count (D : Domain A) (s : Point A) (d : Nat)
    (hall : ∀ t, size D t = d * size D s → ∀ a, s.val a → t.val a) :
    k D (d * size D s) = k (spaces D s) d := by
  apply match_sel _ _ (fun t u => size (spaces D s) u = d ∧ pull s u = t)
  · rintro t u ⟨hu,rfl⟩
    refine ⟨?_,hu⟩
    have e : size D (pull s u) = _ := pull_size D s u
    rw [e,hu,Nat.mul_comm]
  · intro t ht
    have h := pull_push s t (hall t ht)
    have he : size D (pull s (push s t)) = _ := pull_size D s (push s t)
    rw [h,ht,Nat.mul_comm d] at he
    refine ⟨push s t, fun u => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact push_pull _ _
    · rintro rfl
      exact ⟨(Nat.eq_of_mul_eq_mul_left (size_pos D s) he).symm,h⟩
  · intro u hu
    exact ⟨pull s u, fun _ => and_iff_right hu⟩

theorem index_three_counts (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {d : Nat} (hd : d ∣ D.card) : k D d = 1 ∨ k D d = 4 := by
  by_cases h3 : 3 ∣ d
  · obtain ⟨r,rfl⟩ := h3
    rw [hc] at hd
    have hr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    obtain ⟨a,ha⟩ := hr
    let s := meet (cycPt D x) (torsion A r)
    have hs : size D s = r := cyc_torsion D hx ⟨a,ha⟩
    have he : k D (3*r) = k (spaces D s) 3 := by
      apply Eq.trans (congrArg (fun u => k D (3*u)) hs.symm)
      apply quotient_count
      rw [hs]
      exact fun t ht => contains_fixed D hx hc ht
    rw [he]
    apply three_count (spaces D s) (x := s.property.coset x) (m := a)
    · have hpos := Nat.pos_of_dvd_of_pos ⟨r,by rw [ha,Nat.mul_comm]⟩ hx.1
      refine ⟨hpos, fun t => ?_⟩
      rw [lifted_kill]
      change cyc x (t • x) ∧ r • (t • x) = 0 ↔ a ∣ t
      rw [and_iff_right (show cyc x (t • x) from ⟨t,rfl⟩), factor_criterion hx ha]
    · apply Nat.eq_of_mul_eq_mul_left (size_pos D s)
      rw [show size D s * (spaces D s).card = D.card from (lagrange _ _ _).symm, hs,hc,ha]
      ac_rfl
  · exact Or.inl (prime_to_three D hx hc hd h3)


/-! Passage from elements of prescribed orders to concrete additive models. -/
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop :=
  ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧
    ∀ x y : Fin n, f (x+y) = f x + f y

def productModel (A : Type) [IntModule A] (n : Nat) : Prop :=
  ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧
    ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y

theorem onto_of_card (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f)
    (hc : d.card = e.card) : Function.Surjective f := by
  have he := sz_inj d e f (fun _ => True) (fun _ _ _ _ h => hi h)
  rw [sz_full, hc, ← sz_full e] at he
  have hp := eq_of_incl (d := e) (p := fun y => ∃ x, True ∧ f x = y) (q := fun _ => True)
    (fun _ _ => trivial) he.symm
  intro y
  have hy : ∃ x, True ∧ f x = y := (congrFun hp y).mpr trivial
  obtain ⟨x,_,hx⟩ := hy
  exact ⟨x,hx⟩

theorem to_cyclic (D : Domain A) (hx : IsOrd x D.card) : cyclicModel A D.card := by
  letI : NeZero D.card := ⟨Nat.ne_of_gt hx.1⟩
  let f : Fin D.card → A := fun i => i.val • x
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (hx.injective i.isLt j.isLt e)
  exact ⟨f,hi,onto_of_card (finDom _) D f hi (fin_card _),finite_add hx.kill⟩

theorem of_cyclic {n : Nat} (hn : 0 < n) (e : cyclicModel A n) :
    ∃ x : A, IsOrd x n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨f,hi,_,hf⟩ := e
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [AddCommMonoid.zero_add] at h
    grind -abstractProof
  have hm (n' : Nat) : f (n' • (1 : Fin n)) = n' • f 1 := by
    induction n' with
    | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,h0]
    | succ i ih => rw [NatModule.add_one_nsmul,hf,ih,NatModule.add_one_nsmul]
  refine ⟨f 1,hn,fun t => ?_⟩
  rw [←hm, fin_one, ←fin_zero_iff, ←h0]
  exact ⟨fun h => hi h,congrArg f⟩

theorem of_product {n : Nat} (hn : 0 < n) (e : productModel A n) :
    ∃ x : A, IsOrd x n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨f,hi,_,hf⟩ := e
  let g : Fin n → A := fun t => f (0,t)
  have hg (x y) : g (x+y) = g x + g y := by
    simpa only [g,AddCommMonoid.zero_add] using hf (0,x) (0,y)
  have h0 : g 0 = 0 := by
    have h := hg 0 0
    rw [AddCommMonoid.zero_add] at h
    grind -abstractProof
  have hm (n' : Nat) : g (n' • (1 : Fin n)) = n' • g 1 := by
    induction n' with
    | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,h0]
    | succ i ih => rw [NatModule.add_one_nsmul,hg,ih,NatModule.add_one_nsmul]
  refine ⟨g 1,hn,fun t => ?_⟩
  rw [←hm, fin_one, ←fin_zero_iff, ←h0]
  exact ⟨fun h => congrArg Prod.snd (hi h),congrArg g⟩

theorem to_product (D : Domain A) (hx : Maximal x m)
    (hq : (spaces D (cycPt D x)).card = 3) (hd : 3 ∣ m) : productModel A m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hx.1.1⟩
  let s := cycPt D x
  obtain ⟨q,hord⟩ := cauchy (spaces D s) prime_three (show 3 ∣ (spaces D s).card from ⟨1,by
    rw [show (spaces D s).card = 3 from hq]⟩)
  obtain ⟨y,hy,hmap⟩ := hx.lift D hd q hord.kill
  have hmx (i : Nat) : s.property.coset (i • x) = 0 :=
    (zero_iff s _).mpr (show cyc x (i • x) from ⟨i,rfl⟩)
  let f : Fin 3 × Fin m → A := fun a => a.1.val • y + a.2.val • x
  have hfi (a : Fin 3 × Fin m) : s.property.coset (f a) = a.1.val • q := by
    change s.property.coset (a.1.val • y) + s.property.coset (a.2.val • x) = _
    rw [hmx,AddCommMonoid.add_zero,smul_coset,show s.property.coset y = q from hmap]
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he := congrArg s.property.coset h
    rw [hfi,hfi] at he
    have hac : a = c := Fin.ext (hord.injective a.isLt c.isLt he)
    subst c
    have h' : b.val • x = d.val • x := by
      change a.val • y + b.val • x = a.val • y + d.val • x at h
      grind -abstractProof
    rw [show b = d from Fin.ext (hx.1.injective b.isLt d.isLt h')]
  have hc : (prodDomain (finDom 3) (finDom m)).card = D.card := by
    rw [product_card (finDom 3) (finDom m), fin_card, fin_card, lagrange D s (spaces D s),
      show D.sum (ind s.val) = m from hx.1.card D,show (spaces D s).card = 3 from hq,Nat.mul_comm]
  refine ⟨f,hi,onto_of_card _ _ f hi hc,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [f,finite_add hy a c,finite_add hx.1.kill b d]
  grind -abstractProof


theorem lift_local (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬2 ∣ E.card) (test : localTest E) :
    localTest D := by
  intro d hd
  rw [quotient_card D E p hz] at hd
  by_cases h2 : 2 ∣ d
  · obtain ⟨r,rfl⟩ := h2
    have hr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    rw [even_inner D E p hz ho, Nat.mul_left_comm]
    exact Nat.dvd_mul_left_of_dvd (test r hr) 2
  · have hd' := (prime_two.coprime h2).symm.dvd_of_dvd_mul_left hd
    rw [odd_inner D E p hz hz2 ho hd']
    exact test d hd'

theorem two_elements (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (ho : ¬2 ∣ E.card) : tor D 2 = 2 := by
  have h := unique_hall E (show E.card = 1*E.card by simp) (Nat.coprime_one_left _)
  have e := even_inner D E p hz ho 1
  rw [h, Nat.mul_one] at e
  rw [line_count D prime_two,e]

theorem models_of_test (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (two : tor D 2 = 2) (test : localTest D) :
    cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3)) := by
  obtain ⟨x,m,hx⟩ := exponent D
  have e := lagrange D (cycPt D x) (spaces D _)
  rw [show D.sum (ind (cycPt D x).val) = m from hx.1.card D] at e
  rcases hx.index D two test with h|⟨h3,hd⟩
  · rw [h,Nat.mul_one] at e
    left
    rw [←hn]
    exact to_cyclic D (x := x) (e.symm ▸ hx.1)
  · rw [h3] at e
    right
    refine ⟨by omega,?_⟩
    rw [show 2*n/3 = m by omega]
    exact to_product D hx h3 hd

theorem test_of_models (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (h : cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) :
    ∀ d, d ∣ D.card → k D d = 1 ∨ k D d = 4 := by
  intro d hd
  have hp := positive D 0
  rcases h with h | ⟨h9,h⟩
  · rw [←hn] at h
    obtain ⟨x,hx⟩ := of_cyclic hp h
    exact Or.inl (cyclic_count D hx hd)
  · obtain ⟨x,hx⟩ := of_product (by omega : 0 < 2*n/3) h
    exact index_three_counts D hx (by omega) hd

/-- Appendix A.1. The predicate counts all actual subgroups of the inversion
extension by their order. The two models are additive bijections from
C_(2n) or C_3 × C_(2n/3), respectively. No input on subgroup counts,
subgroup types, quotient data or classification is required. -/
theorem classification (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (hz : z ≠ 0) (hz2 : z+z=0) :
    passes (doubleDom D).card (counts D z) ↔
    (¬ 2 ∣ n) ∧ (cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) := by
  let E := baseQuotient D hz2
  let p := canonical hz2
  have he : E.card = n := by
    have hh := quotient_card D E p hz
    omega
  rw [reduction D E p hz hz2]
  constructor
  · rintro ⟨ho,test⟩
    exact ⟨he ▸ ho, models_of_test D hn (two_elements D E p hz ho)
      (lift_local D E p hz hz2 ho test)⟩
  · rintro ⟨ho,h⟩
    have ho' : ¬2 ∣ E.card := he.symm ▸ ho
    refine ⟨ho',fun d hd => ?_⟩
    have hd' := Nat.dvd_trans hd (show E.card ∣ D.card from ⟨2,by omega⟩)
    rw [← odd_inner D E p hz hz2 ho' hd]
    rcases test_of_models D hn h d hd' with h1|h4
    · rw [h1]; exact Nat.one_dvd _
    · rw [h4]; exact Nat.dvd_mul_right _ _


/-! The local counts used in the alternative Sylow calculation. -/
theorem rank_lines (D : Domain A) {p r : Nat} (hp : Prime p) (h : tor D p = p^r) :
    k D p = lines p r := by
  have he := line_count D hp
  have hp' := hp.1
  rw [h, geometric p r (by omega)] at he
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) (Nat.add_left_cancel he.symm)

theorem tor_product (D : Domain A) (E : Domain B) (q : Nat) :
    tor (prodDomain D E) q = tor D q * tor E q := by
  unfold tor size sz
  rw [product_sum D E, ← D.mulRight]
  apply D.congr
  intro a
  rw [← E.mulLeft]
  apply E.congr
  intro b
  have e : (torsion (A × B) q).val (a,b) ↔ (torsion A q).val a ∧ (torsion B q).val b :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  by_cases h : (torsion A q).val a
  · simp [ind,e,h]
  · simp [ind,e,h]

theorem tor_cyclic {n : Nat} [NeZero n] {r : Nat} (hr : r ∣ n) :
    tor (finDom n) r = r := by
  have hx : IsOrd (1 : Fin n) n := ⟨Nat.pos_of_ne_zero (NeZero.ne n),fun i => by
    rw [fin_one, fin_zero_iff]⟩
  have he := cyc_torsion (finDom n) hx hr
  have hall := full_cyclic (finDom n) (x := (1:Fin n)) (by rw [fin_card]; exact hx)
  have heq : (fun a : Fin n => cyc 1 a ∧ r • a = 0) = (torsion (Fin n) r).val :=
    funext fun a => propext (and_iff_right (hall a))
  rw [heq] at he
  exact he

theorem count_thirteen {a b : Nat} [NeZero a] [NeZero b] (ha : 9 ∣ a) (hb : 9 ∣ b) :
    k (prodDomain (finDom a) (finDom b)) 9 = 13 := by
  let D := prodDomain (finDom a) (finDom b)
  have h3 : tor D 3 = 9 := by
    unfold D
    rw [tor_product, tor_cyclic (Nat.dvd_trans (by decide : 3 ∣ 9) ha),
      tor_cyclic (Nat.dvd_trans (by decide : 3 ∣ 9) hb)]
  have h9 : tor D 9 = 81 := by unfold D; rw [tor_product, tor_cyclic ha, tor_cyclic hb]
  have he := nine_count D h3
  change k D 9 = _
  omega

theorem count_four (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {y : A} (hy : (3:Nat) • y = 0) (ny : ¬cyc x y) {r : Nat} (hd : 3*r ∣ m) :
    k D (3*r) = 4 := by
  obtain ⟨a,ha⟩ := hd
  have hr : m = r*(3*a) := by rw [ha]; ac_rfl
  let s := meet (cycPt D x) (torsion A r)
  let Q := spaces D s
  let g := s.property.coset x
  let v := s.property.coset y
  have hs : size D s = r := cyc_torsion D hx ⟨_,hr⟩
  have he : k D (3*r) = k Q 3 := by
    apply Eq.trans (congrArg (fun u => k D (3*u)) hs.symm)
    apply quotient_count
    rw [hs]
    exact fun t ht => contains_fixed D hx hc ht
  have hg : IsOrd g (3*a) := by
    have hpos := Nat.pos_of_dvd_of_pos ⟨r,by rw [hr,Nat.mul_comm]⟩ hx.1
    refine ⟨hpos, fun t => ?_⟩
    unfold g
    rw [lifted_kill]
    change cyc x (t • x) ∧ r • (t • x) = 0 ↔ 3*a ∣ t
    rw [and_iff_right (show cyc x (t • x) from ⟨t,rfl⟩), factor_criterion hx hr]
  have hq : Q.card = 3*(3*a) := by
    apply Nat.eq_of_mul_eq_mul_left (size_pos D s)
    rw [show size D s * Q.card = D.card from (lagrange _ _ _).symm, hs,hc,hr]
    ac_rfl
  have hv : (3:Nat) • v = 0 := by
    unfold v
    rw [← smul_coset, hy]
    rfl
  have nv : ¬cyc g v := by
    rintro ⟨i,hi⟩
    apply ny
    unfold g v at hi
    rw [←smul_coset] at hi
    obtain ⟨j,hj⟩ := ((s.property.coset_eq_iff _ _).mp hi.symm).1
    exact ⟨j+i, by rw [NatModule.add_nsmul,hj]; grind -abstractProof⟩
  rw [he]
  rcases three_count Q hg hq with h1|h4
  · have ht := line_count Q prime_three
    rw [h1] at ht
    have hle := cyc_torsion Q hg (show 3 ∣ 3*a from Nat.dvd_mul_right _ _)
    have eq := eq_of_incl (d := Q) (p := fun b => cyc g b ∧ (3:Nat) • b = 0)
      (q := (torsion _ 3).val) (fun _ h => h.2) (hle.trans ht.symm)
    exact (nv (((congrFun eq v).mpr hv).1)).elim
  · exact h4

theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro a ha
  have hp := Nat.pos_of_dvd_of_pos ha (by decide)
  have hl := Nat.le_of_dvd (by decide) ha
  by_cases h2 : a = 2
  · subst a
    omega
  by_cases h3 : a = 3
  · subst a
    omega
  by_cases h4 : a = 4
  · subst a
    omega
  omega

/-- The nontrivial square on C₂ × C₅² gives six order-five subgroups. -/
theorem example_hundred :
    let E := prodDomain (finDom 5) (finDom 5)
    let D := prodDomain (finDom 2) E
    let z := ((1:Fin 2),(0 : Fin 5 × Fin 5))
    z ≠ 0 ∧ z+z=0 ∧ (doubleDom D).card = 100 ∧ counts D z 5 = 6 ∧
      ¬passes (doubleDom D).card (counts D z) := by
  intro E D z
  have he : E.card = 25 := by
    unfold E
    rw [product_card (finDom 5) (finDom 5),fin_card]
  have hd : (doubleDom D).card = 100 := by
    unfold D
    rw [group_order, product_card (finDom 2) E, fin_card, he]
  have hz : z ≠ 0 := fun h => (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.fst h)
  have hz2 : z + z = 0 :=
    Prod.ext (by decide : (1:Fin 2)+1=0) (AddCommMonoid.zero_add _)
  let p := TwoFactors.short (0 : Fin 5 × Fin 5) (AddCommMonoid.zero_add _)
  have h5 : k E 5 = 6 := by
    have h := line_count E prime_five
    unfold E at h
    rw [tor_product,tor_cyclic (Nat.dvd_refl 5)] at h
    unfold E
    omega
  have hc := (histogram D E p hz hz2 (by rw [he];decide)).row₁ 5 (by rw [he];decide)
  have e : counts D z 5 = 6 := hc.trans h5
  exact ⟨hz,hz2,hd,e,by rw [hd]; exact counterexample e⟩

end
end Dicyclic.OrderTypes

end
