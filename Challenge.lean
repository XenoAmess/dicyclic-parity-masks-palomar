module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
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
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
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
end Base
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
end Lattice
end Dicyclic.Inversion
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
variable {H K U V T : A → Prop}
variable {f : A → A}
variable {U' V' : A → Prop}
end Dicyclic.Flags
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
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
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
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
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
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
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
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
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
variable {k : Nat} [NeZero k]
namespace TwoFactors
end TwoFactors
end Dicyclic.Types
namespace Dicyclic.PSOS
end Dicyclic.PSOS
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
variable {x : A} {m : Nat}
end
end Dicyclic.OrderTypes
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]
def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)
end Dicyclic.Newton
namespace Dicyclic.Bounds
def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c
private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n
end Dicyclic.Bounds
namespace Dicyclic.Mixed
end Dicyclic.Mixed
namespace Dicyclic.Mixed
end Dicyclic.Mixed
namespace Dicyclic.Tails
def q (n : Nat) : Rat := (1/2 : Rat)^n
def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n
def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
variable {α : Type}
namespace Params
variable (p : Params)
end Params
namespace Params
variable (p : Params)
end Params
open Dicyclic.Bounds
open Dicyclic.Bounds Dicyclic.Mixed
open Dicyclic.Bounds
open Dicyclic.Mixed
open Dicyclic.Mixed Dicyclic.Bounds
open Dicyclic.Mixed
end Dicyclic.Tails
namespace Dicyclic.Variation
end Dicyclic.Variation
namespace Dicyclic.MatrixHit
end Dicyclic.MatrixHit
namespace Dicyclic.MatrixHit
end Dicyclic.MatrixHit
namespace Dicyclic.MatrixHit
end Dicyclic.MatrixHit
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k
end
end Dicyclic.Flags
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def rangeTwo (x : A) := dbl (fun _ => True) x
end
end Dicyclic.Flags
namespace Dicyclic.CyclicLimits
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
variable {j n m : Nat}
def consFin (x : A × (Fin j → A)) : Fin (j+1) → A := Fin.cases x.1 x.2
omit [IntModule A] in
theorem cons_surj : Function.Surjective (consFin (A := A) (j := j)) := by sorry
def vectors (D : Domain A) : (j : Nat) → Domain (Fin j → A)
  | 0 => ⟨[0], by simp, fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | j+1 => ontoDomain (prodDomain D (vectors D j)) consFin cons_surj
abbrev Coordinates (n m : Nat) := (Fin n → Fin 4) × (Fin m → Fin 2)
def OfType (B : Type) [IntModule B] (n m : Nat) := ∃ f : Coordinates n m → B, Function.Injective f ∧ Function.Surjective f ∧ ∀ a b, f (a+b) = f a + f b
end
end Dicyclic.CyclicLimits
namespace Dicyclic.InternalBounds
end Dicyclic.InternalBounds
namespace Dicyclic.Cover
end Dicyclic.Cover
namespace Dicyclic.Flags
end Dicyclic.Flags
namespace Dicyclic.RelativeFlags
end Dicyclic.RelativeFlags
namespace Dicyclic.KernelFlags
end Dicyclic.KernelFlags
namespace Dicyclic.GaussianProducts
open Dicyclic.Tails Dicyclic.Variation
def ways (n a b h : Nat) : Nat := Flags.gauss a h * Flags.gauss (n-a) (b-h) * 2^((a-h)*(b-h))
def chance (n a b h : Nat) : Rat := (ways n a b h : Rat) / (Flags.gauss n b : Rat)
open Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.OrderTypes Dicyclic.Types
open Lean.Grind Dicyclic.Flags
end Dicyclic.GaussianProducts
namespace Dicyclic.MomentLaw
end Dicyclic.MomentLaw
namespace Dicyclic.IntersectionLimit
end Dicyclic.IntersectionLimit
namespace Dicyclic.MixedChecks
structure Sample where
  n : Nat
  m : Nat
  mass : Nat
  moments : List Nat
  outside : Nat
  good : Nat
  direct : Option (List Nat)
structure Degree where
  r : Nat
  m : Nat
  total : Nat
  numerator : Nat
  denominator : Nat
  count : Nat
  num : Nat
  den : Nat
def samples : List Sample := [ ⟨0, 0, 1, [1], 1, 1, some [1]⟩, ⟨0, 1, 3, [9], 3, 9, some [9]⟩, ⟨0, 2, 11, [121], 11, 121, some [121]⟩, ⟨0, 3, 51, [2601], 51, 2601, some [2601]⟩, ⟨0, 4, 307, [94249], 307, 94249, some [94249]⟩, ⟨0, 5, 2451, [6007401], 2451, 6007401, some [6007401]⟩, ⟨0, 6, 26387, [696273769], 26387, 696273769, none⟩, ⟨1, 0, 7, [49, 16], 7, 41, some [33, 16]⟩, ⟨1, 1, 27, [729, 224], 27, 617, some [505, 224]⟩, ⟨1, 2, 131, [17161, 5056], 131, 14633, some [12105, 5056]⟩, ⟨1, 3, 819, [670761, 191360], 819, 575081, some [479401, 191360]⟩, ⟨1, 4, 6739, [45414121, 12646144], 6739, 39091049, none⟩, ⟨1, 5, 74259, [5514399081, 1507667456], 74259, 4760565353, none⟩, ⟨1, 6, 1111187, [1234736548969, 333052140544], 1111187, 1068210478697, none⟩, ⟨2, 0, 75, [5625, 2976, 256], 75, 4329, some [3161, 2208, 256]⟩, ⟨2, 1, 387, [149769, 76608, 6144], 387, 116073, some [85449, 58176, 6144]⟩, ⟨2, 2, 2547, [6487209, 3228288, 249856], 2547, 5060457, none⟩, ⟨2, 3, 21843, [477116649, 232236288, 17498112], 21843, 374122089, none⟩, ⟨2, 4, 248595, [61799474025, 29560441344, 2187526144], 248595, 48659897961, none⟩, ⟨2, 5, 3812499, [14535148625001, 6859922936832, 500672495616], 3812499, 11480691528297, none⟩, ⟨2, 6, 79756179, [6361048088680041, 2971888523814912, 214875923021824], 79756179, 5036260769038953, none⟩, ⟨3, 0, 1347, [1814409, 1210944, 157696, 4096], 1347, 1316457, none⟩, ⟨3, 1, 9459, [89472681, 58396800, 7483392, 180224], 9459, 65413737, none⟩, ⟨3, 2, 85587, [7325134569, 4686479616, 589496320, 13828096], 85587, 5387718249, none⟩, ⟨3, 3, 1016595, [1033465394025, 650246177280, 80671997952, 1852571648], 1016595, 763983303273, none⟩, ⟨3, 4, 16115859, [259720911307881, 161221048697856, 19773051633664, 448852393984], 16115859, 192761938149993, none⟩, ⟨3, 5, 345705363, [119512198006961769, 73410026933913600, 8929189511036928, 200686620901376], 345705363, 88977274293416553, none⟩, ⟨4, 0, 42483, [1804805289, 1386622080, 230092800, 8601600, 65536], 42483, 1262774889, none⟩, ⟨4, 1, 411219, [169101065961, 127488211200, 20747059200, 781516800, 5505024], 411219, 118974153321, none⟩, ⟨4, 2, 5160723, [26633061882729, 19753190208000, 3171726458880, 118291169280, 818937856], 5160723, 18840870142569, none⟩, ⟨4, 3, 85457043, [7302906198303849, 5341167586206720, 847676532326400, 31452294021120, 214198910976], 85457043, 5189734573699689, none⟩, ⟨4, 4, 1895848851, [3594242865838020201, 2599173235924715520, 408927940037836800, 15074975023104000, 102054278201344], 1895848851, 2563789587070481001, none⟩, ⟨5, 0, 2441811, [5962440959721, 4999282239744, 946255626240, 46595112960, 495714304, 1048576], 2441811, 4059618783849, none⟩, ⟨5, 1, 32821011, [1077218763062121, 889555905778176, 166509571276800, 8025817743360, 88058363904, 171966464], 32821011, 737936389452393, none⟩, ⟨5, 2, 574703763, [330284415206360169, 268877024963011584, 49743844792074240, 2381106448957440, 26055263911936, 50348425216], 574703763, 227400980762030697, none⟩, ⟨5, 3, 13324082067, [177531162928150992489, 142781964189862348800, 26172864478193909760, 1242747193534709760, 13634496003833856, 26007704698880], 13324082067, 122768110535275098729, none⟩, ⟨6, 0, 262151955, [68723647510322025, 61193413341172224, 12698025418358784, 702478649917440, 10270062673920, 29859250176, 16777216], 262151955, 45999694839231081, none⟩, ⟨6, 1, 4921903251, [24225131612204369001, 21253719036540920832, 4352370502075416576, 241066428223979520, 3435234594914304, 10486145875968, 5435817984], 4921903251, 16294234115913134697, none⟩, ⟨6, 2, 120733834131, [14576658703971820525161, 12624192492532215662592, 2558978864732552822784, 140648967913781329920, 2002419442457247744, 6128572519415808, 3157069398016], 120733834131, 9852175873129892786793, none⟩, ⟨7, 0, 53622933651, [2875419013339548189801, 2662264703121034945536, 584442382013286580224, 36029219159732649984, 582091329937342464, 2413402169278464, 1849453182976, 268435456], 53622933651, 1898782820171359892073, none⟩, ⟨8, 0, 21172019534739, [448254411179369822027798121, 427018770250203140889200640, 97755416070941332655308800, 6310850992764688112025600, 116374175071077660622848, 526298824480401653760, 590056532213760000, 116366770176000, 4294967296], 21172019534739, 293631718625120727578620521, none⟩, ⟨7, 1, 1411032226707, [1991011944805714644063849, 1819621433666334326999040, 395435827359603672219648, 24019006287559237042176, 394187092166543671296, 1586670644483850240, 1291412645609472, 172872433664], 1411032226707, 1322016890984349152752233, none⟩]
def degrees : List Degree := [ ⟨1, 0, 10, 23, 25, 10, 23, 25⟩, ⟨1, 1, 6, 1, 1, 6, 1, 1⟩, ⟨2, 0, 90, 21, 25, 90, 21, 25⟩, ⟨2, 1, 42, 59, 63, 42, 59, 63⟩, ⟨3, 0, 1476, 11671, 15129, 1476, 11671, 15129⟩, ⟨3, 1, 516, 1615, 1849, 516, 1615, 1849⟩, ⟨4, 0, 44466, 39866521, 54922921, 44466, 39866521, 54922921⟩, ⟨4, 1, 11442, 2968345, 3636649, 11442, 2968345, 3636649⟩, ⟨5, 0, 2497800, 7528094903, 10831605625, 2497800, 7528094903, 10831605625⟩, ⟨5, 1, 467208, 13901819, 18045909, 467208, 13901819, 18045909⟩, ⟨6, 0, 265124430, 146811761455969, 216947417848225, 265124430, 146811761455969, 216947417848225⟩, ⟨6, 1, 35793486, 26163646289513, 35588156667561, 35793486, 26163646289513, 35588156667561⟩, ⟨7, 0, 53924462388, 1490132292181048121, 2243709601724403289, 53924462388, 1490132292181048121, 2243709601724403289⟩, ⟨7, 1, 5223431988, 4977711995105555, 7017551886126963, 5223431988, 4977711995105555, 7017551886126963⟩, ⟨8, 0, 21231246377178, 101558000745605231615249, 154583615476143329848849, 21231246377178, 101558000745605231615249, 154583615476143329848849⟩, ⟨8, 1, 1470259069146, 658142273626409575775, 953113637745177429087, 1470259069146, 658142273626409575775, 953113637745177429087⟩]
end Dicyclic.MixedChecks
namespace Dicyclic.LiftMaps
end Dicyclic.LiftMaps
namespace Dicyclic.NullLaw
end Dicyclic.NullLaw
namespace Dicyclic.KernelLaw
end Dicyclic.KernelLaw
namespace Dicyclic.MixedChecks
open Dicyclic.Bounds Dicyclic.GaussianProducts Dicyclic.KernelLaw
def cut (n a b : Nat) (f : Nat → Nat) := sigma (min a b+1) fun h => if b-h ≤ n-a then ways n a b h * f h else 0
def exponent (r c b : Nat) := b*(r-c)+2*r-b-c
def second (r t C d : Nat) := sigma (C+1) (fun B => cut C d B (fun u => 2^(exponent r C B-t*u)))
def first (r t c C L : Nat) := sigma (c+1) fun b => 2^(exponent r c b) * cut c L b (second r t C)
def moment (n m t : Nat) := Flags.gauss n t * sigma (n-t+1) fun a => Flags.gauss (n-t) a * sigma (n-t+1) fun A => cut (n-t) a A (fun j => first (n+m) t (m+a) (m+A) (m+j))
def weights (n m t a b : Nat) := Flags.gauss (n-t) a * Flags.gauss (m+a) b * 2^(exponent (n+m) (m+a) b)
def external (n m : Nat) := sigma (n+1) fun a => sigma (m+a+1) (weights n m 0 a)
def inside (r : Nat) := sigma (r+1) fun c => sigma (c+1) fun b => Flags.gauss r c * Flags.gauss c b * 2^(b*(r-c))
def typed (r n : Nat) (f : Nat → Nat → Nat) := sigma (n+1) fun b => sigma (r-b+1) fun e => f (b+e) b
def mult (r n a b : Nat) := if n ≤ r ∧ b ≤ n ∧ b ≤ a ∧ a ≤ r then Flags.gauss n b * 2^(b*(r-a))*Flags.gauss (r-b) (a-b) else 0
def idx (r n a b : Nat) := 2^(r+n-(a+b))
def localMass (r n a b : Nat) := typed a b fun i j => mult a b i j * idx r n i j
def mass (r n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, a, b => localMass r n a b ^ 2 - typed a b fun i j =>
      if i+j<a+b then mult a b i j * mass r n k i j else 0
def atType (r n a b : Nat) := mass r n (a+b+1) a b
def exceptions (r n : Nat) := typed r n fun a b => if localMass r n a b ^ 2 = typed a b (fun i j => mult a b i j * atType r n i j) ∧ atType r n a b % idx r n a b = 0 then 0 else 1
def chains (r n a b : Nat) := mult r n a b + mult r n (a+1) b * mult (a+1) b a b + mult r n a (b+1) * mult a (b+1) a b
def good (r n : Nat) := typed r n fun a b => (atType r n a b / idx r n a b)*chains r n a b
def bins (v : List Nat) (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let t := n-k
    let tail := bins v n k
    ((v[t]?.getD 0) - sigma k (fun i => Flags.gauss (t+i+1) t * (tail[i]?.getD 0))) :: tail
def gaussian (n : Nat) (h : List Nat) (t : Nat) := sigma (n+1) fun j => Flags.gauss j t * (h[j]?.getD 0)
def success (n : Nat) (h : List Nat) := sigma (n+1) fun j => (h[j]?.getD 0) * 2^(n-j)
def factor : Nat → Int
  | 0 => 1
  | j+1 => factor j * (1-2^(j+1))
def newtonSum (n : Nat) (v : List Nat) : Nat → Int
  | 0 => 0
  | j+1 => newtonSum n v j + ((v[j]?.getD 0) : Int)*factor j * 2^(n-j)
open Dicyclic.Tails
def S (n : Nat) (f : Nat → Rat) := sum (unsigned n) f
def meet (n a b : Nat) (f : Nat → Rat) := S (min a b) fun h => if b-h ≤ n-a then chance n a b h * f h else 0
def conditional (t N m c b C B : Nat) := meet N (c-m) (C-m) fun j => meet c (j+m) b fun d => meet C d B fun u => q (t*u)
def rationalMoment (n m t : Nat) := (Flags.gauss n t : Rat) * S (n-t) (fun a => S (m+a) (fun b => S (n-t) (fun A => S (m+A) (fun B => (weights n m t a b : Rat) * weights n m t A B * conditional t (n-t) m (m+a) b (m+A) B))))
theorem sigma_cast (n : Nat) (f : Nat → Nat) : (sigma (n+1) f : Rat) = S n (fun a => (f a : Rat)) := by sorry
theorem S_eq (n : Nat) {f g : Nat → Rat} (h : ∀ i, i ≤ n → f i=g i) : S n f = S n g := by sorry
theorem meet_eq (n a b : Nat) {f g : Nat → Rat} (h : ∀ i, i ≤ b → f i=g i) : meet n a b f = meet n a b g := by sorry
theorem cut_cast (n a b : Nat) (f : Nat → Nat) (hb : b ≤ n) : (cut n a b f : Rat) = (Flags.gauss n b : Rat)*meet n a b (fun h => (f h : Rat)) := by sorry
theorem second_cast (r t C d : Nat) (h : C+t ≤ r) : (second r t C d : Rat) = S C (fun B => ((Flags.gauss C B : Rat)*((2^(exponent r C B) : Nat):Rat)) * meet C d B (fun u => q (t*u))) := by sorry
theorem S_left (n : Nat) (w : Rat) (f : Nat → Rat) : w*S n f = S n (fun i => w*f i) := by sorry
theorem S_swap (n m : Nat) (f : Nat → Nat → Rat) : S n (fun a => S m (f a)) = S m (fun b => S n (fun a => f a b)) := by sorry
theorem meet_left (n a b : Nat) (w : Rat) (f : Nat → Rat) : meet n a b (fun i => w*f i) = w*meet n a b f := by sorry
theorem meet_S (n a b c : Nat) (f : Nat → Nat → Rat) : meet n a b (fun i => S c (f i)) = S c (fun j => meet n a b (fun i => f i j)) := by sorry
def inner (r c b : Nat) := (Flags.gauss c b : Rat)*((2^(exponent r c b) : Nat):Rat)
theorem first_cast (r t c C L : Nat) (hc : C+t ≤ r) : (first r t c C L : Rat) = S c (fun b => inner r c b * S C (fun B => inner r C B * meet c L b (fun d => meet C d B (fun u => q (t*u))))) := by sorry
theorem moment_cast (n m t : Nat) (ht : t ≤ n) : (moment n m t : Rat) = rationalMoment n m t := by sorry
def Sample.histogram (x : Sample) := bins x.moments x.n (x.n+1)
def Sample.momentOK (x : Sample) : Prop := x.moments = (List.range (x.n+1)).map (moment x.n x.m) ∧ x.mass = external x.n x.m
def Sample.typesOK (x : Sample) : Prop :=
  let r := x.n+x.m
  x.outside = localMass r x.n r x.n ∧ x.good = MixedChecks.good r x.n ∧ exceptions r x.n = 0
def Sample.binsOK (x : Sample) : Prop :=
  let h := x.histogram
  x.mass = x.outside ∧ x.moments.head? = some (x.mass^2) ∧
  h.length = x.n+1 ∧ x.moments = (List.range (x.n+1)).map (gaussian x.n h) ∧
  success x.n h = x.good*2^x.n ∧
  newtonSum x.n x.moments (x.n+1) = ((x.good*2^x.n : Nat):Int) ∧
  x.direct = (if 2*x.n+x.m ≤ 5 then some h else none)
def Degree.matches (y : Degree) (x : Sample) : Prop := x.n+x.m=y.r ∧ x.m=y.m ∧ y.total = inside y.r + x.mass ∧ y.count = typed y.r y.r (mult y.r y.r) + x.outside ∧ y.total = y.count ∧ 0 < y.total ∧ 0 < y.denominator ∧ 0 < y.den ∧ y.numerator * y.total^2 + y.denominator*x.mass^2 = y.denominator*(y.total^2 + x.good) ∧ y.num * y.count^2 + y.den*x.outside^2 = y.den*(y.count^2 + x.good) ∧ y.numerator = y.num ∧ y.denominator = y.den
instance (x : Sample) : Decidable x.momentOK := by unfold Sample.momentOK;infer_instance
instance (x : Sample) : Decidable x.typesOK := by unfold Sample.typesOK;infer_instance
instance (x : Sample) : Decidable x.binsOK := by unfold Sample.binsOK;infer_instance
instance (y : Degree) (x : Sample) : Decidable (y.matches x) := by unfold Degree.matches;infer_instance
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
def order (n m : Nat) := 2^(2*n+m)
def plus (n x y : Nat) := (x ^^^ y) ^^^ ((x &&& y &&& (2^n-1)) <<< n)
def elems (n m H : Nat) := (List.range (order n m)).filter H.testBit
def translate (n m H x : Nat) := (elems n m H).foldr (fun y a => 2^(plus n y x) ||| a) 0
def extend (n m H x : Nat) :=
  let A := H ||| translate n m H x
  if n=0 then A else
    let xx := plus n x x
    A ||| translate n m H xx ||| translate n m H (plus n x xx)
def seek : Nat → List Nat → Nat → Bool
  | 0, l, y => l.contains y
  | _+1, [], _ => false
  | k+1, l, y =>
    let a := l.length/2
    let x := l[a]?.getD 0
    if y=x then true else if y<x then seek k (l.take a) y else seek k (l.drop (a+1)) y
def covered (n m : Nat) (l : List Nat) : Bool := l.contains 1 && l.all fun H => (List.range (order n m)).all fun x => H.testBit x || seek 8 l (extend n m H x)
def closed (n m H : Nat) : Bool :=
  let e := elems n m H
  H < 2^(order n m) && H.testBit 0 &&
  e.all (fun x => e.all (fun y => H.testBit (plus n x y)))
def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::l => x < y && increasing (y::l)
variable {n m H K x y : Nat} {hs : List Nat}
theorem seek_sound (fuel : Nat) (h : seek fuel hs y = true) : y ∈ hs := by sorry
theorem translate_bit (n m H x a : Nat) : (translate n m H x).testBit a = true ↔ ∃ y ∈ elems n m H, plus n y x = a := by sorry
theorem closed_bit (h : closed n m K = true) (hx : K.testBit x = true) : x ∈ elems n m K := by sorry
theorem closed_zero (h : closed n m K = true) : K.testBit 0 = true := by sorry
theorem closed_add (h : closed n m K = true) (hx : K.testBit x = true) (hy : K.testBit y = true) : K.testBit (plus n x y) = true := by sorry
def subset (H K : Nat) := ∀ i, H.testBit i = true → K.testBit i = true
theorem extended (hh : closed n m H = true) (hk : closed n m K = true) (hs : subset H K) (hx : K.testBit x = true) : subset (extend n m H x) K ∧ subset H (extend n m H x) ∧ (extend n m H x).testBit x = true := by sorry
theorem complete (h : covered n m hs = true) (hc : ∀ H ∈ hs, closed n m H = true) (hk : closed n m K = true) : K ∈ hs := by sorry
theorem ascending (h : increasing hs = true) : hs.Pairwise (· < ·) := by sorry
theorem contains_double (n m H K d : Nat) : translate n m H (d <<< n) &&& K ≠ 0 ↔ ∃ y ∈ elems n m H, K.testBit (plus n y (d <<< n)) = true := by sorry
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
def directLists : List (Nat × Nat × List Nat) := [ (0, 0, [1]), (0, 1, [1, 3]), (0, 2, [1, 3, 5, 9, 15]), (0, 3, [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255]), (0, 4, [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255, 257, 513, 771, 1025, 1285, 1545, 2049, 2313, 2565, 3075, 3855, 4097, 4369, 4641, 5185, 6273, 8193, 8481, 8721, 9345, 10305, 12291, 13107, 15555, 16385, 16705, 17025, 17425, 18465, 20485, 21845, 23205, 24585, 26265, 26985, 32769, 33153, 33345, 33825, 34833, 36873, 38505, 39321, 40965, 42405, 43605, 49155, 50115, 52275, 61455, 65535]), (0, 5, [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255, 257, 513, 771, 1025, 1285, 1545, 2049, 2313, 2565, 3075, 3855, 4097, 4369, 4641, 5185, 6273, 8193, 8481, 8721, 9345, 10305, 12291, 13107, 15555, 16385, 16705, 17025, 17425, 18465, 20485, 21845, 23205, 24585, 26265, 26985, 32769, 33153, 33345, 33825, 34833, 36873, 38505, 39321, 40965, 42405, 43605, 49155, 50115, 52275, 61455, 65535, 65537, 131073, 196611, 262145, 327685, 393225, 524289, 589833, 655365, 786435, 983055, 1048577, 1114129, 1179681, 1310785, 1572993, 2097153, 2162721, 2228241, 2359425, 2621505, 3145731, 3342387, 3932355, 4194305, 4259905, 4325505, 4456465, 4718625, 5242885, 5570645, 5898405, 6291465, 6684825, 6881385, 8388609, 8454273, 8519745, 8650785, 8912913, 9437193, 9830505, 10027161, 10485765, 10813605, 11141205, 12582915, 12779715, 13369395, 15728655, 16711935, 16777217, 16843009, 16908801, 17040385, 17303553, 17829889, 18882561, 20987905, 25198593, 33554433, 33620481, 33685761, 33818625, 34079745, 34611201, 35655681, 37781505, 41959425, 50331651, 50529027, 51121155, 53489667, 62963715, 67108865, 67175425, 67241985, 67371265, 67633665, 68173825, 69238785, 71307265, 75505665, 83886085, 84215045, 84544005, 89149445, 94412805, 100663305, 101058825, 101254665, 106991625, 110125065, 134217729, 134285313, 134349825, 134480385, 134742273, 135299073, 136331265, 138420225, 142610433, 150994953, 151389705, 151587081, 157310985, 160469001, 167772165, 168102405, 168428805, 173056005, 178278405, 201326595, 201526275, 202113795, 204521475, 213921795, 251658255, 252645135, 267448335, 268435457, 268505089, 268574721, 268713985, 268992513, 269484289, 270533121, 272630785, 276826113, 285212689, 286331153, 287449617, 289686545, 294160401, 301989921, 303178017, 304157217, 306742305, 310659105, 335544385, 336871745, 338199105, 339809345, 344074305, 402653313, 404259201, 405029505, 406987905, 411113601, 536870913, 536944641, 537006081, 537165825, 537411585, 537920001, 538968321, 541067265, 545260545, 553648161, 554832417, 555819297, 558385185, 562332705, 570425361, 571548177, 572657937, 574916625, 579355665, 603979905, 605569665, 606372225, 608311425, 612443265, 671088705, 672432705, 673726785, 675358785, 679613505, 805306371, 805515267, 806141955, 808452867, 817892355, 855638067, 858993459, 869059635, 1006633155, 1010615235, 1019428035, 1073741825, 1073823745, 1073905665, 1074008065, 1074274305, 1074791425, 1075841025, 1077936385, 1082130945, 1090519105, 1091834945, 1093150785, 1094795585, 1099072065, 1107296385, 1108878465, 1109661825, 1111654785, 1115767425, 1140850705, 1141982225, 1143113745, 1145311505, 1149772305, 1207959585, 1209173025, 1210140705, 1212686625, 1216614945, 1342177285, 1342525445, 1342873605, 1347421445, 1352665605, 1426063445, 1431655765, 1437248085, 1509949605, 1515890085, 1520786085, 1610612745, 1611042825, 1611227145, 1616906505, 1620051465, 1711276185, 1718000025, 1721329305, 1761607785, 1768515945, 1771476585, 2147483649, 2147581953, 2147631105, 2147753985, 2148012033, 2148534273, 2149581825, 2151678465, 2155872513, 2164260993, 2165840001, 2166629505, 2168603265, 2172748161, 2181038145, 2182359105, 2183664705, 2185331265, 2189574465, 2214592545, 2215790625, 2216789025, 2219315745, 2223251745, 2281701393, 2282850321, 2283947025, 2286166545, 2290618641, 2415919113, 2416336905, 2416545801, 2422212105, 2425358601, 2516582505, 2523502185, 2526439785, 2566914201, 2573624985, 2576980377, 2684354565, 2684723205, 2685030405, 2689600005, 2694841605, 2768240805, 2774162085, 2779096485, 2852126805, 2857740885, 2863289685, 3221225475, 3221471235, 3222024195, 3224374275, 3233809155, 3271557315, 3275504835, 3284386755, 3422552115, 3425946675, 3435934515, 4026531855, 4027576335, 4042264335, 4278190335, 4294967295]), (1, 0, [1, 5, 15]), (1, 1, [1, 5, 15, 17, 65, 85, 165, 255]), (1, 2, [1, 5, 15, 17, 65, 85, 165, 255, 257, 1025, 1285, 2565, 3855, 4097, 4369, 5185, 16385, 16705, 17425, 20485, 21845, 23205, 40965, 42405, 43605, 61455, 65535]), (1, 3, [1, 5, 15, 17, 65, 85, 165, 255, 257, 1025, 1285, 2565, 3855, 4097, 4369, 5185, 16385, 16705, 17425, 20485, 21845, 23205, 40965, 42405, 43605, 61455, 65535, 65537, 262145, 327685, 655365, 983055, 1048577, 1114129, 1310785, 4194305, 4259905, 4456465, 5242885, 5570645, 5898405, 10485765, 10813605, 11141205, 15728655, 16711935, 16777217, 16843009, 17040385, 17829889, 20987905, 67108865, 67175425, 67371265, 68173825, 71307265, 83886085, 84215045, 84544005, 89149445, 94412805, 167772165, 168102405, 168428805, 173056005, 178278405, 251658255, 252645135, 267448335, 268435457, 268505089, 268713985, 269484289, 272630785, 285212689, 286331153, 289686545, 335544385, 336871745, 339809345, 1073741825, 1073823745, 1074008065, 1074791425, 1077936385, 1090519105, 1091834945, 1094795585, 1140850705, 1141982225, 1145311505, 1342177285, 1342525445, 1342873605, 1347421445, 1352665605, 1426063445, 1431655765, 1437248085, 1509949605, 1515890085, 1520786085, 2684354565, 2684723205, 2685030405, 2689600005, 2694841605, 2768240805, 2774162085, 2779096485, 2852126805, 2857740885, 2863289685, 4026531855, 4027576335, 4042264335, 4278190335, 4294967295]), (2, 0, [1, 17, 51, 257, 1285, 4097, 4369, 6273, 8721, 13107, 16705, 21845, 36873, 39321, 65535]), (2, 1, [1, 17, 51, 257, 1285, 4097, 4369, 6273, 8721, 13107, 16705, 21845, 36873, 39321, 65535, 65537, 1048577, 1114129, 2228241, 3342387, 16777217, 16843009, 17829889, 67371265, 84215045, 142610433, 160469001, 268435457, 268505089, 269484289, 285212689, 286331153, 287449617, 336871745, 411113601, 570425361, 571548177, 572657937, 855638067, 858993459, 1077936385, 1094795585, 1145311505, 1347421445, 1431655765, 1718000025, 2148012033, 2165840001, 2290618641, 2416545801, 2576980377, 2863289685, 3435934515, 4294967295])]
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
def extendsAll (z : Nat × Nat × List Nat) := covered z.1 z.2.1 z.2.2
theorem covered_first : (directLists.take 6).all extendsAll = true := by sorry
theorem covered_last : (directLists.drop 6).all extendsAll = true := by sorry
theorem coverage (z : Nat × Nat × List Nat) (hz : z ∈ directLists) : extendsAll z = true := by sorry
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
open Dicyclic.Bounds
def family (n m : Nat) (hs : List Nat) : Bool := increasing hs && hs.all (closed n m) && hs.length == typed (n+m) n (mult (n+m) n)
def index (n m H : Nat) := order n m / (elems n m H).length
def defect (n m H K : Nat) := n - Nat.log2 (sigma (2^n) fun d => if translate n m H (d <<< n) &&& K = 0 then 0 else 1)
def directBin (n m : Nat) (hs : List Nat) (i : Nat) := if n=0 then if i=0 then ((hs.map (index n m)).sum)^2 else 0 else (hs.map (fun H => index n m H * (hs.map (fun K => if defect n m H K = i then index n m K else 0)).sum)).sum
def directHistogram (n m : Nat) (hs : List Nat) := (List.range (n+1)).map (directBin n m hs)
theorem lists_valid : directLists.all (fun z => family z.1 z.2.1 z.2.2) = true := by sorry
theorem tests : directLists.all (fun z => samples.any (fun x => x.n == z.1 && x.m == z.2.1 && x.direct == some (directHistogram z.1 z.2.1 z.2.2))) = true := by sorry
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
def four (b c : Bool) : Fin 4 := (if b then 1 else 0)+(if c then 2 else 0)
def two (b : Bool) : Fin 2 := if b then 1 else 0
def decode (n m x : Nat) : Coordinates n m := (fun i => four (x.testBit i.val) (x.testBit (i.val+n)), fun i => two (x.testBit (i.val+2*n)))
variable {n m x y H : Nat}
theorem plus_bound (hx : x < order n m) (hy : y < order n m) : plus n x y < order n m := by sorry
theorem decode_add (n m x y : Nat) : decode n m (plus n x y) = decode n m x + decode n m y := by sorry
theorem decode_inj (hx : x < order n m) (hy : y < order n m) (h : decode n m x = decode n m y) : x=y := by sorry
theorem decode_onto (a : Coordinates n m) : ∃ x < order n m, decode n m x=a := by sorry
theorem decode_zero (n m : Nat) : decode n m 0 = 0 := by sorry
theorem doubled (n x : Nat) : plus n x x = (x % 2^n) <<< n := by sorry
theorem double_value (m : Nat) (hx : x < 2^n) : decode n m (x <<< n) = decode n m x + decode n m x := by sorry
theorem exponent_four (a : Coordinates n m) : (a+a)+(a+a)=0 := by sorry
def represented (n m H : Nat) (a : Coordinates n m) := ∃ x, H.testBit x = true ∧ decode n m x = a
theorem represented_base (h : closed n m H = true) : Base (represented n m H) := by sorry
theorem bit_bound (h : closed n m H = true) (hx : H.testBit x = true) : x < order n m := by sorry
theorem represented_bit (h : closed n m H = true) (hx : x < order n m) : represented n m H (decode n m x) ↔ H.testBit x = true := by sorry
theorem represented_inj {K : Nat} (h : closed n m H = true) (k : closed n m K = true) (he : represented n m H = represented n m K) : H=K := by sorry
def pack (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => if P k then pack P k ||| 2^k else pack P k
theorem pack_bit (P : Nat → Prop) (k i : Nat) : (pack P k).testBit i = true ↔ i < k ∧ P i := by sorry
theorem pack_bound (P : Nat → Prop) (k : Nat) : pack P k < 2^k := by sorry
theorem represented_onto {S : Coordinates n m → Prop} (s : Base S) : ∃ H, closed n m H = true ∧ represented n m H = S := by sorry
end
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
theorem moments_left : (samples.take 25).all (fun x => decide x.momentOK) = true := by sorry
theorem moments_right : (samples.drop 25).all (fun x => decide x.momentOK) = true := by sorry
theorem bins_all : samples.all (fun x => decide x.binsOK) = true := by sorry
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
theorem types_left : (samples.take 25).all (fun x => decide x.typesOK) = true := by sorry
theorem types_right : (samples.drop 25).all (fun x => decide x.typesOK) = true := by sorry
theorem degrees_all : degrees.all (fun y => samples.any (fun x => decide (y.matches x))) = true := by sorry
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
def mixedGrid := (List.range 7).flatMap fun n => ((List.range 7).filter (fun m => n+m ≤ 8)).map (fun m => (n,m))
def elementaryGrid := (List.range 8).flatMap fun k => (List.range 2).map (fun m => (k+1,m))
theorem checked (x : Sample) (hx : x ∈ samples) : x.momentOK ∧ x.typesOK ∧ x.binsOK := by sorry
theorem rational_test (x : Sample) (hx : x ∈ samples) (t : Nat) (ht : t ≤ x.n) : x.moments[t]? = some (gaussian x.n x.histogram t) ∧ rationalMoment x.n x.m t = (gaussian x.n x.histogram t : Rat) := by sorry
theorem mixed_sample {n m : Nat} (hn : n ≤ 6) (hm : m ≤ 6) (hr : n+m ≤ 8) : ∃ x ∈ samples, x.n=n ∧ x.m=m := by sorry
theorem mixed_checks {n m : Nat} (hn : n ≤ 6) (hm : m ≤ 6) (hr : n+m ≤ 8) : ∃ x ∈ samples, x.n=n ∧ x.m=m ∧ x.momentOK ∧ x.typesOK ∧ x.binsOK ∧ external n m = localMass (n+m) n (n+m) n ∧ success n x.histogram = good (n+m) n * 2^n ∧ ∀ t ≤ n, rationalMoment n m t = (gaussian n x.histogram t : Rat) := by sorry
theorem direct_checks {n m : Nat} (h : 2*n+m ≤ 5) : ∃ x ∈ samples, x.n=n ∧ x.m=m ∧ x.direct=some x.histogram ∧ x.histogram.length=n+1 ∧ success n x.histogram = good (n+m) n * 2^n ∧ ∀ t ≤ n, rationalMoment n m t = (gaussian n x.histogram t : Rat) := by sorry
theorem elementary_checks {r m : Nat} (hl : 1 ≤ r) (hr : r ≤ 8) (hm : m ≤ 1) : ∃ y ∈ degrees, ∃ x ∈ samples, y.r=r ∧ y.m=m ∧ x.n=r-m ∧ x.m=m ∧ y.matches x ∧ x.momentOK ∧ x.typesOK ∧ x.binsOK ∧ y.total = y.count ∧ (y.numerator : Rat)/y.denominator = (y.num : Rat)/y.den ∧ newtonSum x.n x.moments (x.n+1) = ((good r (r-m) * 2^(r-m) : Nat) : Int) := by sorry
end Dicyclic.MixedChecks
namespace Dicyclic.MixedChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
variable {n m x y H K : Nat}
theorem fin_sum (r : Nat) (f : Nat → Nat) : (finDom r).sum (fun i => f i.val) = ((List.range r).map f).sum := by sorry
theorem represented_count (d : Domain (Coordinates n m)) (h : closed n m H = true) : sz d (represented n m H) = (elems n m H).length := by sorry
theorem represented_index (d : Domain (Coordinates n m)) (h : closed n m H = true) : index n m H = d.card / sz d (represented n m H) := by sorry
theorem shift_bound (m : Nat) (hx : x < 2^n) : x <<< n < order n m := by sorry
theorem sum_bit (h : closed n m H = true) (k : closed n m K = true) (hx : x < 2^n) : translate n m H (x <<< n) &&& K ≠ 0 ↔ SumMem (represented n m H) (represented n m K) (decode n m (x <<< n)) := by sorry
theorem sigma_fin (r : Nat) (f : Nat → Nat) : Bounds.sigma r f = (finDom r).sum (fun i => f i.val) := by sorry
theorem represented_defect (d : Domain (Coordinates n m)) (h : closed n m H = true) (k : closed n m K = true) : defect n m H K = n - Nat.log2 (sz d (fun a => rangeTwo a ∧ SumMem (represented n m H) (represented n m K) a)) := by sorry
def directGrid := (List.range 3).flatMap fun n => (List.range (6-2*n)).map fun m => (n,m)
theorem direct_grid : directLists.map (fun z => (z.1,z.2.1)) = directGrid := by sorry
theorem complete_histogram (h : 2*n+m ≤ 5) : ∃ hs : List Nat, hs.Nodup ∧ (∀ H, H ∈ hs ↔ closed n m H = true) ∧ (∀ U : Coordinates n m → Prop, Base U ↔ ∃ H ∈ hs, represented n m H = U) ∧ ∃ s ∈ samples, s.n=n ∧ s.m=m ∧ s.direct = some (directHistogram n m hs) ∧ directHistogram n m hs = s.histogram := by sorry
end
end Dicyclic.MixedChecks
