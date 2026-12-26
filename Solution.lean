module

public import FoundationsB

@[expose] public section
section -- MixedChecksClosure
/-! A finite enumeration certificate for all subgroup masks. Starting with the
zero subgroup, closure under adjoining a single element guarantees completeness.
The search depth bounds the cost of looking up a mask. Successful lookups are
proved sound without any assumption about ordering. -/
namespace Dicyclic.MixedChecks
set_option maxHeartbeats 25000000
set_option maxRecDepth 20000

def order (n m : Nat) := 2^(2*n+m)
def plus (n x y : Nat) :=
  (x ^^^ y) ^^^ ((x &&& y &&& (2^n-1)) <<< n)

def elems (n m H : Nat) := (List.range (order n m)).filter H.testBit

def translate (n m H x : Nat) :=
  (elems n m H).foldr (fun y a => 2^(plus n y x) ||| a) 0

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

def covered (n m : Nat) (l : List Nat) : Bool :=
  l.contains 1 && l.all fun H =>
    (List.range (order n m)).all fun x =>
      H.testBit x || seek 8 l (extend n m H x)
def closed (n m H : Nat) : Bool :=
  let e := elems n m H
  H < 2^(order n m) && H.testBit 0 &&
  e.all (fun x => e.all (fun y => H.testBit (plus n x y)))

def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::l => x < y && increasing (y::l)


variable {n m H K x y : Nat} {hs : List Nat}

theorem seek_sound (fuel : Nat) (h : seek fuel hs y = true) : y ∈ hs := by
  induction fuel generalizing hs with
  | zero => exact List.contains_iff_mem.mp h
  | succ k ih =>
    cases hs with
    | nil => simp [seek] at h
    | cons z l =>
      have ha : (z::l).length / 2 < (z::l).length := by simp;omega
      rw [seek] at h
      case x_3 => simp
      dsimp only at h
      rw [List.getElem?_eq_getElem ha,Option.getD_some] at h
      split at h
      next hy => rw [hy]; exact List.getElem_mem _
      next =>
        split at h
        · exact List.mem_of_mem_take (ih h)
        · exact List.mem_of_mem_drop (ih h)

theorem translate_bit (n m H x a : Nat) :
    (translate n m H x).testBit a = true ↔
      ∃ y ∈ elems n m H, plus n y x = a := by
  unfold translate
  induction elems n m H with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_iff,ih,List.mem_cons]
    constructor
    · rintro (h|⟨u,hu,he⟩)
      · exact ⟨y,.inl rfl,h⟩
      · exact ⟨u,.inr hu,he⟩
    · rintro ⟨u,rfl|hu,he⟩
      · exact .inl he
      · exact .inr ⟨u,hu,he⟩

theorem closed_bit (h : closed n m K = true) (hx : K.testBit x = true) :
    x ∈ elems n m K := by
  have hk : K < 2^(order n m) := by
    simp only [closed,Bool.and_eq_true,decide_eq_true_iff] at h
    exact h.1.1
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,hx⟩
  apply Classical.byContradiction
  intro hh
  have hlt := Nat.lt_of_lt_of_le hk
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt hh))
  rw [Nat.testBit_lt_two_pow hlt] at hx
  contradiction

theorem closed_zero (h : closed n m K = true) : K.testBit 0 = true := by
  simp only [closed,Bool.and_eq_true] at h
  exact h.1.2

theorem closed_add (h : closed n m K = true) (hx : K.testBit x = true)
    (hy : K.testBit y = true) : K.testBit (plus n x y) = true := by
  have ax := closed_bit h hx
  have ay := closed_bit h hy
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at h
  exact h.2 x ax y ay

def subset (H K : Nat) := ∀ i, H.testBit i = true → K.testBit i = true

theorem extended (hh : closed n m H = true) (hk : closed n m K = true)
    (hs : subset H K) (hx : K.testBit x = true) :
    subset (extend n m H x) K ∧ subset H (extend n m H x) ∧
    (extend n m H x).testBit x = true := by
  have ht {x i} (hx : K.testBit x = true) (hi : (translate n m H x).testBit i = true) :
      K.testBit i = true := by
    obtain ⟨y,hy,rfl⟩ := (translate_bit ..).mp hi
    exact closed_add hk (hs _ (List.mem_filter.mp hy).2) hx
  have ht' := closed_add hk hx hx
  have hi : (translate n m H x).testBit x = true :=
    (translate_bit ..).mpr ⟨0,closed_bit hh (closed_zero hh),by simp [plus]⟩
  unfold extend
  dsimp only
  split
  · simp only [subset,Nat.testBit_or,Bool.or_eq_true]
    exact ⟨fun i h => h.elim (hs i) (ht hx),fun i h => .inl h, .inr hi⟩
  · simp only [subset,Nat.testBit_or,Bool.or_eq_true]
    exact ⟨fun i h => h.elim (fun p => p.elim (fun q => q.elim (hs i) (ht hx))
      (ht ht')) (ht (closed_add hk hx ht')),fun i h => .inl (.inl (.inl h)),.inl (.inl (.inr hi))⟩

theorem complete (h : covered n m hs = true)
    (hc : ∀ H ∈ hs, closed n m H = true) (hk : closed n m K = true) : K ∈ hs := by
  simp only [covered,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true] at h
  have step (l : List Nat) (hl : ∀ x ∈ l, x ∈ elems n m K) :
      ∃ H ∈ hs, subset H K ∧ ∀ x ∈ l, H.testBit x = true := by
    induction l with
    | nil =>
      refine ⟨1,h.1,?_,by simp⟩
      intro i hi
      have zero : 0=i := by
        rw [show (1:Nat) = 2^0 from rfl,Nat.testBit_two_pow] at hi
        exact of_decide_eq_true hi
      rw [← zero]
      exact closed_zero hk
    | cons a l ih =>
      obtain ⟨H,hH,hs',hb⟩ := ih (fun x hx => hl x (.tail _ hx))
      have ha := List.mem_filter.mp (hl a (.head _))
      rcases h.2 H hH a ha.1 with hm|hm
      · exact ⟨H,hH,hs',by rintro x h;rcases List.mem_cons.mp h with rfl|h;exact hm;exact hb x h⟩
      · obtain ⟨h₁,h₂,h₃⟩ := extended (hc H hH) hk hs' ha.2
        refine ⟨_,seek_sound _ hm,h₁,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact h₃
        · exact h₂ x (hb x hx)
  obtain ⟨H,hH,h₁,h₂⟩ := step (elems n m K) (fun _ h => h)
  have he : H=K := Nat.eq_of_testBit_eq fun i =>
    Bool.eq_iff_iff.mpr ⟨h₁ i,fun hi => h₂ _ (closed_bit hk hi)⟩
  exact he ▸ hH


theorem ascending (h : increasing hs = true) : hs.Pairwise (· < ·) := by
  induction hs with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [increasing,Bool.and_eq_true,decide_eq_true_iff] at h
      have hb := ih h.2
      rw [List.pairwise_cons]
      refine ⟨?_,hb⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h.1
      exact Nat.lt_trans h.1 ((List.pairwise_cons.mp hb).1 _ hx)

theorem contains_double (n m H K d : Nat) :
    translate n m H (d <<< n) &&& K ≠ 0 ↔
      ∃ y ∈ elems n m H, K.testBit (plus n y (d <<< n)) = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit]
    by_cases hi : (translate n m H (d <<< n)).testBit i = true
    · obtain ⟨y,hy,rfl⟩ := (translate_bit ..).mp hi
      have hf : K.testBit (plus n y (d <<< n)) ≠ true := fun hx => he ⟨y,hy,hx⟩
      simp [hf]
    · simp [hi]
  · rintro ⟨y,hy,hk⟩ he
    have h := congrArg (fun a : Nat => a.testBit (plus n y (d <<< n))) he
    rw [Nat.testBit_and,Nat.zero_testBit,hk,
      (translate_bit ..).mpr ⟨y,hy,rfl⟩] at h
    contradiction

end Dicyclic.MixedChecks

end
section -- MixedChecksMasks

/-! Subgroup masks generated by code/MixedChecks.py. Each group element
uses n low bits for the parities of the order-four coordinates, n bits
for their high digits, followed by m bits for the factors of order two. -/
namespace Dicyclic.MixedChecks

def directLists : List (Nat × Nat × List Nat) := [
  (0, 0, [1]),
  (0, 1, [1, 3]),
  (0, 2, [1, 3, 5, 9, 15]),
  (0, 3, [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255]),
  (0, 4, [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255, 257, 513, 771, 1025, 1285, 1545, 2049, 2313, 2565, 3075, 3855, 4097, 4369, 4641, 5185, 6273, 8193, 8481, 8721, 9345, 10305, 12291, 13107, 15555, 16385, 16705, 17025, 17425, 18465, 20485, 21845, 23205, 24585, 26265, 26985, 32769, 33153, 33345, 33825, 34833, 36873, 38505, 39321, 40965, 42405, 43605, 49155, 50115, 52275, 61455, 65535]),
  (0, 5, [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255, 257, 513, 771, 1025, 1285, 1545, 2049, 2313, 2565, 3075, 3855, 4097, 4369, 4641, 5185, 6273, 8193, 8481, 8721, 9345, 10305, 12291, 13107, 15555, 16385, 16705, 17025, 17425, 18465, 20485, 21845, 23205, 24585, 26265, 26985, 32769, 33153, 33345, 33825, 34833, 36873, 38505, 39321, 40965, 42405, 43605, 49155, 50115, 52275, 61455, 65535, 65537, 131073, 196611, 262145, 327685, 393225, 524289, 589833, 655365, 786435, 983055, 1048577, 1114129, 1179681, 1310785, 1572993, 2097153, 2162721, 2228241, 2359425, 2621505, 3145731, 3342387, 3932355, 4194305, 4259905, 4325505, 4456465, 4718625, 5242885, 5570645, 5898405, 6291465, 6684825, 6881385, 8388609, 8454273, 8519745, 8650785, 8912913, 9437193, 9830505, 10027161, 10485765, 10813605, 11141205, 12582915, 12779715, 13369395, 15728655, 16711935, 16777217, 16843009, 16908801, 17040385, 17303553, 17829889, 18882561, 20987905, 25198593, 33554433, 33620481, 33685761, 33818625, 34079745, 34611201, 35655681, 37781505, 41959425, 50331651, 50529027, 51121155, 53489667, 62963715, 67108865, 67175425, 67241985, 67371265, 67633665, 68173825, 69238785, 71307265, 75505665, 83886085, 84215045, 84544005, 89149445, 94412805, 100663305, 101058825, 101254665, 106991625, 110125065, 134217729, 134285313, 134349825, 134480385, 134742273, 135299073, 136331265, 138420225, 142610433, 150994953, 151389705, 151587081, 157310985, 160469001, 167772165, 168102405, 168428805, 173056005, 178278405, 201326595, 201526275, 202113795, 204521475, 213921795, 251658255, 252645135, 267448335, 268435457, 268505089, 268574721, 268713985, 268992513, 269484289, 270533121, 272630785, 276826113, 285212689, 286331153, 287449617, 289686545, 294160401, 301989921, 303178017, 304157217, 306742305, 310659105, 335544385, 336871745, 338199105, 339809345, 344074305, 402653313, 404259201, 405029505, 406987905, 411113601, 536870913, 536944641, 537006081, 537165825, 537411585, 537920001, 538968321, 541067265, 545260545, 553648161, 554832417, 555819297, 558385185, 562332705, 570425361, 571548177, 572657937, 574916625, 579355665, 603979905, 605569665, 606372225, 608311425, 612443265, 671088705, 672432705, 673726785, 675358785, 679613505, 805306371, 805515267, 806141955, 808452867, 817892355, 855638067, 858993459, 869059635, 1006633155, 1010615235, 1019428035, 1073741825, 1073823745, 1073905665, 1074008065, 1074274305, 1074791425, 1075841025, 1077936385, 1082130945, 1090519105, 1091834945, 1093150785, 1094795585, 1099072065, 1107296385, 1108878465, 1109661825, 1111654785, 1115767425, 1140850705, 1141982225, 1143113745, 1145311505, 1149772305, 1207959585, 1209173025, 1210140705, 1212686625, 1216614945, 1342177285, 1342525445, 1342873605, 1347421445, 1352665605, 1426063445, 1431655765, 1437248085, 1509949605, 1515890085, 1520786085, 1610612745, 1611042825, 1611227145, 1616906505, 1620051465, 1711276185, 1718000025, 1721329305, 1761607785, 1768515945, 1771476585, 2147483649, 2147581953, 2147631105, 2147753985, 2148012033, 2148534273, 2149581825, 2151678465, 2155872513, 2164260993, 2165840001, 2166629505, 2168603265, 2172748161, 2181038145, 2182359105, 2183664705, 2185331265, 2189574465, 2214592545, 2215790625, 2216789025, 2219315745, 2223251745, 2281701393, 2282850321, 2283947025, 2286166545, 2290618641, 2415919113, 2416336905, 2416545801, 2422212105, 2425358601, 2516582505, 2523502185, 2526439785, 2566914201, 2573624985, 2576980377, 2684354565, 2684723205, 2685030405, 2689600005, 2694841605, 2768240805, 2774162085, 2779096485, 2852126805, 2857740885, 2863289685, 3221225475, 3221471235, 3222024195, 3224374275, 3233809155, 3271557315, 3275504835, 3284386755, 3422552115, 3425946675, 3435934515, 4026531855, 4027576335, 4042264335, 4278190335, 4294967295]),
  (1, 0, [1, 5, 15]),
  (1, 1, [1, 5, 15, 17, 65, 85, 165, 255]),
  (1, 2, [1, 5, 15, 17, 65, 85, 165, 255, 257, 1025, 1285, 2565, 3855, 4097, 4369, 5185, 16385, 16705, 17425, 20485, 21845, 23205, 40965, 42405, 43605, 61455, 65535]),
  (1, 3, [1, 5, 15, 17, 65, 85, 165, 255, 257, 1025, 1285, 2565, 3855, 4097, 4369, 5185, 16385, 16705, 17425, 20485, 21845, 23205, 40965, 42405, 43605, 61455, 65535, 65537, 262145, 327685, 655365, 983055, 1048577, 1114129, 1310785, 4194305, 4259905, 4456465, 5242885, 5570645, 5898405, 10485765, 10813605, 11141205, 15728655, 16711935, 16777217, 16843009, 17040385, 17829889, 20987905, 67108865, 67175425, 67371265, 68173825, 71307265, 83886085, 84215045, 84544005, 89149445, 94412805, 167772165, 168102405, 168428805, 173056005, 178278405, 251658255, 252645135, 267448335, 268435457, 268505089, 268713985, 269484289, 272630785, 285212689, 286331153, 289686545, 335544385, 336871745, 339809345, 1073741825, 1073823745, 1074008065, 1074791425, 1077936385, 1090519105, 1091834945, 1094795585, 1140850705, 1141982225, 1145311505, 1342177285, 1342525445, 1342873605, 1347421445, 1352665605, 1426063445, 1431655765, 1437248085, 1509949605, 1515890085, 1520786085, 2684354565, 2684723205, 2685030405, 2689600005, 2694841605, 2768240805, 2774162085, 2779096485, 2852126805, 2857740885, 2863289685, 4026531855, 4027576335, 4042264335, 4278190335, 4294967295]),
  (2, 0, [1, 17, 51, 257, 1285, 4097, 4369, 6273, 8721, 13107, 16705, 21845, 36873, 39321, 65535]),
  (2, 1, [1, 17, 51, 257, 1285, 4097, 4369, 6273, 8721, 13107, 16705, 21845, 36873, 39321, 65535, 65537, 1048577, 1114129, 2228241, 3342387, 16777217, 16843009, 17829889, 67371265, 84215045, 142610433, 160469001, 268435457, 268505089, 269484289, 285212689, 286331153, 287449617, 336871745, 411113601, 570425361, 571548177, 572657937, 855638067, 858993459, 1077936385, 1094795585, 1145311505, 1347421445, 1431655765, 1718000025, 2148012033, 2165840001, 2290618641, 2416545801, 2576980377, 2863289685, 3435934515, 4294967295])]

end Dicyclic.MixedChecks

end
section -- MixedChecksCoverage

/-! Verify all extensions, including each missing generator in each
candidate subgroup. -/
namespace Dicyclic.MixedChecks
set_option maxHeartbeats 25000000
set_option maxRecDepth 20000

def extendsAll (z : Nat × Nat × List Nat) := covered z.1 z.2.1 z.2.2

theorem covered_first : (directLists.take 6).all extendsAll = true := by decide +kernel
theorem covered_last : (directLists.drop 6).all extendsAll = true := by decide +kernel

theorem coverage (z : Nat × Nat × List Nat) (hz : z ∈ directLists) : extendsAll z = true := by
  rw [← List.take_append_drop 6 directLists,List.mem_append] at hz
  exact hz.elim (List.all_eq_true.mp covered_first z) (List.all_eq_true.mp covered_last z)

end Dicyclic.MixedChecks

end
section -- MixedChecksPairs

/-! Independent enumeration of the statistic in the small mixed grids.
For a double a, membership in H+K is equivalent to nonempty
intersection of H+a with K. For n=0 there is just the zero double. -/
namespace Dicyclic.MixedChecks
open Dicyclic.Bounds
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

def family (n m : Nat) (hs : List Nat) : Bool :=
  increasing hs && hs.all (closed n m) && hs.length == typed (n+m) n (mult (n+m) n)

def index (n m H : Nat) := order n m / (elems n m H).length

def defect (n m H K : Nat) :=
  n - Nat.log2 (sigma (2^n) fun d => if translate n m H (d <<< n) &&& K = 0 then 0 else 1)

def directBin (n m : Nat) (hs : List Nat) (i : Nat) :=
  if n=0 then
    if i=0 then ((hs.map (index n m)).sum)^2 else 0
  else
    (hs.map (fun H => index n m H * (hs.map (fun K =>
      if defect n m H K = i then index n m K else 0)).sum)).sum

def directHistogram (n m : Nat) (hs : List Nat) :=
  (List.range (n+1)).map (directBin n m hs)

theorem lists_valid : directLists.all (fun z => family z.1 z.2.1 z.2.2) = true := by
  decide +kernel

theorem tests : directLists.all (fun z => samples.any (fun x =>
    x.n == z.1 && x.m == z.2.1 && x.direct == some (directHistogram z.1 z.2.1 z.2.2))) = true := by
  decide +kernel

end Dicyclic.MixedChecks

end
section -- MixedChecksEncoding

/-! Interpret the finite checks in the original additive coordinate groups. -/
namespace Dicyclic.MixedChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def four (b c : Bool) : Fin 4 := (if b then 1 else 0)+(if c then 2 else 0)
def two (b : Bool) : Fin 2 := if b then 1 else 0
def decode (n m x : Nat) : Coordinates n m :=
  (fun i => four (x.testBit i.val) (x.testBit (i.val+n)),
   fun i => two (x.testBit (i.val+2*n)))

variable {n m x y H : Nat}

theorem plus_bound (hx : x < order n m) (hy : y < order n m) : plus n x y < order n m := by
  apply Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hy)
  have he := Nat.and_lt_two_pow (x &&& y) (show 2^n-1 < 2^n by have := Nat.two_pow_pos n;omega)
  rw [Nat.shiftLeft_eq]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he (Nat.two_pow_pos _))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem decode_add (n m x y : Nat) :
    decode n m (plus n x y) = decode n m x + decode n m y := by
  apply Prod.ext
  · funext i
    change four ((plus n x y).testBit i.val) ((plus n x y).testBit (i.val+n)) =
      four (x.testBit i.val) (x.testBit (i.val+n)) + four (y.testBit i.val) (y.testBit (i.val+n))
    have h : ∀ a b c d : Bool, four (a ^^ b) ((c ^^ d) ^^ (a && b)) = four a c + four b d :=
      by decide +kernel
    simp only [plus,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,Nat.add_sub_cancel,decide_eq_false (show ¬ i.val ≥ n by omega),
      decide_eq_true i.isLt,decide_eq_true (show i.val+n ≥ n by omega),Bool.false_and,
      Bool.xor_false,Bool.true_and,Bool.and_true,h]
  · funext i
    change two ((plus n x y).testBit (i.val+2*n)) =
      two (x.testBit (i.val+2*n)) + two (y.testBit (i.val+2*n))
    have h : ∀ a b : Bool, two (a ^^ b) = two a + two b := by decide +kernel
    simp only [plus,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,decide_eq_false (show ¬ i.val+2*n-n < n by omega),
      Bool.and_false,Bool.xor_false,h]

theorem decode_inj (hx : x < order n m) (hy : y < order n m)
    (h : decode n m x = decode n m y) : x=y := by
  have hf : ∀ a b c d : Bool, four a b = four c d → a=c ∧ b=d := by decide +kernel
  have ht : ∀ a b : Bool, two a = two b → a=b := by decide +kernel
  have hs (i : Fin n) := hf _ _ _ _ (congrFun (congrArg Prod.fst h) i)
  have hz (i : Fin m) := ht _ _ (congrFun (congrArg Prod.snd h) i)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h₁ : i<n
  · exact (hs ⟨i,h₁⟩).1
  by_cases h₂ : i<2*n
  · have he := (hs ⟨i-n,by omega⟩).2
    simpa only [Nat.sub_add_cancel (show n ≤ i by omega)] using he
  by_cases h₃ : i<2*n+m
  · have he := hz ⟨i-2*n,by omega⟩
    simpa only [Nat.sub_add_cancel (show 2*n ≤ i by omega)] using he
  have he := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h₃)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx he),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy he)]

theorem decode_onto (a : Coordinates n m) : ∃ x < order n m, decode n m x=a := by
  let D := prodDomain (vectors (finDom 4) n) (vectors (finDom 2) m)
  have ht : OfType (Coordinates n m) n m := ⟨id,fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := type_sizes D ht
  let f (x : Fin (order n m)) := decode n m x.val
  have he := sz_inj (finDom (order n m)) D f (fun _ => True)
    (fun x y _ _ h => Fin.ext (decode_inj x.isLt y.isLt h))
  have hd : order n m = D.card := by
    rw [h₂,h₁,← Nat.pow_add,order,show 2*n+m=n+(n+m) by omega]
  conv at he => lhs; rw [sz_full,fin_card,hd,← sz_full D]
  have hh := eq_of_incl (fun _ _ => trivial) he.symm
  have ha : (fun z => ∃ x, True ∧ f x=z) a := hh.symm ▸ trivial
  exact ⟨ha.choose,ha.choose.isLt,ha.choose_spec.2⟩


theorem decode_zero (n m : Nat) : decode n m 0 = 0 := by
  apply Prod.ext <;> funext i <;> simp [decode,four,two] <;> rfl

theorem doubled (n x : Nat) : plus n x x = (x % 2^n) <<< n := by
  have he : (x &&& x &&& (2^n-1)) = x % 2^n := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    cases x.testBit i <;> simp
  rw [plus,he,Nat.xor_self,Nat.zero_xor]

theorem double_value (m : Nat) (hx : x < 2^n) :
    decode n m (x <<< n) = decode n m x + decode n m x := by
  rw [← decode_add,doubled,Nat.mod_eq_of_lt hx]

theorem exponent_four (a : Coordinates n m) : (a+a)+(a+a)=0 := by
  apply Prod.ext
  · funext i
    exact (by decide : ∀ t : Fin 4, (t+t)+(t+t)=0) (a.1 i)
  · funext i
    exact (by decide : ∀ t : Fin 2, (t+t)+(t+t)=0) (a.2 i)

def represented (n m H : Nat) (a : Coordinates n m) :=
  ∃ x, H.testBit x = true ∧ decode n m x = a

theorem represented_base (h : closed n m H = true) : Base (represented n m H) where
  zero := ⟨0,closed_zero h,decode_zero n m⟩
  plus := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨plus n x y,closed_add h hx hy,decode_add n m x y⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    have h₄ := exponent_four (decode n m x)
    exact ⟨_,closed_add h hx (closed_add h hx hx),by rw [decode_add,decode_add];grind⟩

theorem bit_bound (h : closed n m H = true) (hx : H.testBit x = true) :
    x < order n m := List.mem_range.mp (List.mem_filter.mp (closed_bit h hx)).1

theorem represented_bit (h : closed n m H = true) (hx : x < order n m) :
    represented n m H (decode n m x) ↔ H.testBit x = true := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact decode_inj (bit_bound h hy) hx he ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem represented_inj {K : Nat} (h : closed n m H = true) (k : closed n m K = true)
    (he : represented n m H = represented n m K) : H=K := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hi
    rw [← represented_bit k (bit_bound h hi),← he,represented_bit h (bit_bound h hi)]
    exact hi
  · intro hi
    rw [← represented_bit h (bit_bound k hi),he,represented_bit k (bit_bound k hi)]
    exact hi





theorem pack_bit (P : Nat → Prop) (k i : Nat) :
    (pack P k).testBit i = true ↔ i < k ∧ P i := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack]
    split
    next h =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_iff,ih]
      by_cases e : k=i
      · subst i; simp [h]
      · simp only [e,or_false,show i < k+1 ↔ i < k by omega]
    next h =>
      rw [ih]
      by_cases e : k=i
      · subst i; simp [h]
      · rw [show i < k+1 ↔ i < k by omega]

theorem pack_bound (P : Nat → Prop) (k : Nat) : pack P k < 2^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have h : 2^k < 2^(k+1) := by rw [Nat.pow_succ];have := Nat.two_pow_pos k;omega
    rw [pack]
    split
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih h) h
    · exact Nat.lt_trans ih h

theorem represented_onto {S : Coordinates n m → Prop} (s : Base S) :
    ∃ H, closed n m H = true ∧ represented n m H = S := by
  let P (i : Nat) := S (decode n m i)
  let H := pack P (order n m)
  have h : closed n m H = true := by
    simp only [closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_iff]
    refine ⟨⟨pack_bound _ _,(pack_bit ..).mpr ⟨Nat.two_pow_pos _,?_⟩⟩,?_⟩
    · unfold P;rw [decode_zero];exact s.zero
    intro x hx y hy
    obtain ⟨a,b⟩ := (pack_bit ..).mp (List.mem_filter.mp hx).2
    obtain ⟨c,d⟩ := (pack_bit ..).mp (List.mem_filter.mp hy).2
    apply (pack_bit ..).mpr
    refine ⟨plus_bound a c,?_⟩
    unfold P;rw [decode_add];exact s.plus b d
  refine ⟨H,h,?_⟩
  funext a
  obtain ⟨x,hx,rfl⟩ := decode_onto a
  exact propext ((represented_bit h hx).trans ((pack_bit ..).trans (and_iff_right hx)))

end
end Dicyclic.MixedChecks

end
section -- MixedChecksMoments

/-! Recompute all moments and the complete triangular inversions. -/
namespace Dicyclic.MixedChecks
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

theorem moments_left : (samples.take 25).all (fun x => decide x.momentOK) = true := by
  decide +kernel

theorem moments_right : (samples.drop 25).all (fun x => decide x.momentOK) = true := by
  decide +kernel

theorem bins_all : samples.all (fun x => decide x.binsOK) = true := by decide +kernel

end Dicyclic.MixedChecks

end
section -- MixedChecksTypes

/-! Recompute the independent type recurrence and both degrees. -/
namespace Dicyclic.MixedChecks
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

theorem types_left : (samples.take 25).all (fun x => decide x.typesOK) = true := by
  decide +kernel

theorem types_right : (samples.drop 25).all (fun x => decide x.typesOK) = true := by
  decide +kernel

theorem degrees_all : degrees.all (fun y => samples.any (fun x => decide (y.matches x))) = true := by
  decide +kernel

end Dicyclic.MixedChecks

end
section -- MixedChecks

/-! Exact finite agreement for the grids in limits.py and mixed.py.
The data module retains both independently obtained integer outputs.
Its source generator also reads the raw exhaustive histograms. -/
namespace Dicyclic.MixedChecks

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def mixedGrid := (List.range 7).flatMap fun n =>
  ((List.range 7).filter (fun m => n+m ≤ 8)).map (fun m => (n,m))

def elementaryGrid := (List.range 8).flatMap fun k =>
  (List.range 2).map (fun m => (k+1,m))

theorem grids :
    (samples.take 39).map (fun x => (x.n,x.m)) = mixedGrid ∧
    degrees.map (fun y => (y.r,y.m)) = elementaryGrid ∧
    mixedGrid.length = 39 ∧ elementaryGrid.length = 16 ∧
    samples.length = 42 ∧ (samples.filter (fun x => x.direct.isSome)).length = 12 ∧
    (samples.map (fun x => (x.n,x.m))).Nodup := by decide +kernel

theorem checked (x : Sample) (hx : x ∈ samples) : x.momentOK ∧ x.typesOK ∧ x.binsOK := by
  have he := of_decide_eq_true (List.all_eq_true.mp bins_all x hx)
  rw [← List.take_append_drop 25 samples,List.mem_append] at hx
  rcases hx with h|h
  · exact ⟨of_decide_eq_true (List.all_eq_true.mp moments_left x h),
      of_decide_eq_true (List.all_eq_true.mp types_left x h),he⟩
  exact ⟨of_decide_eq_true (List.all_eq_true.mp moments_right x h),
    of_decide_eq_true (List.all_eq_true.mp types_right x h),he⟩

theorem rational_test (x : Sample) (hx : x ∈ samples) (t : Nat) (ht : t ≤ x.n) :
    x.moments[t]? = some (gaussian x.n x.histogram t) ∧
    rationalMoment x.n x.m t = (gaussian x.n x.histogram t : Rat) := by
  obtain ⟨hm,_,hb⟩ := checked x hx
  have h : t < x.n+1 := by omega
  have a := congrArg (fun v : List Nat => v[t]?) hm.1
  have b := congrArg (fun v : List Nat => v[t]?) hb.2.2.2.1
  simp only [List.getElem?_map,List.getElem?_range h,Option.map_some] at a b
  exact ⟨b,(moment_cast x.n x.m t ht).symm.trans
    (congrArg (fun k : Nat => (k : Rat)) (Option.some.inj (a.symm.trans b)))⟩

theorem mixed_sample {n m : Nat} (hn : n ≤ 6) (hm : m ≤ 6) (hr : n+m ≤ 8) :
    ∃ x ∈ samples, x.n=n ∧ x.m=m := by
  have h : (n,m) ∈ mixedGrid :=
    List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true hr⟩,rfl⟩⟩
  rw [← grids.1] at h
  obtain ⟨x,hx,he⟩ := List.mem_map.mp h
  exact ⟨x,List.mem_of_mem_take hx,Prod.mk.inj he⟩

/-- Every Gaussian moment up to the last possible nonzero order,
the exact external mass and the successful weighted ordered pairs. -/
theorem mixed_checks {n m : Nat} (hn : n ≤ 6) (hm : m ≤ 6) (hr : n+m ≤ 8) :
    ∃ x ∈ samples, x.n=n ∧ x.m=m ∧ x.momentOK ∧ x.typesOK ∧ x.binsOK ∧
      external n m = localMass (n+m) n (n+m) n ∧
      success n x.histogram = good (n+m) n * 2^n ∧
      ∀ t ≤ n, rationalMoment n m t = (gaussian n x.histogram t : Rat) := by
  obtain ⟨x,hx,rfl,rfl⟩ := mixed_sample hn hm hr
  obtain ⟨hm,ht,hb⟩ := checked x hx
  exact ⟨x,hx,rfl,rfl,hm,ht,hb,hm.2.symm.trans (hb.1.trans ht.1),
    hb.2.2.2.2.1.trans (congrArg (· * 2^x.n) ht.2.1),fun t h => (rational_test x hx t h).2⟩

/-- All bins returned by direct enumeration coincide with the
nonnegative inverse histogram and recover every rational moment. -/
theorem direct_checks {n m : Nat} (h : 2*n+m ≤ 5) :
    ∃ x ∈ samples, x.n=n ∧ x.m=m ∧ x.direct=some x.histogram ∧
      x.histogram.length=n+1 ∧
      success n x.histogram = good (n+m) n * 2^n ∧
      ∀ t ≤ n, rationalMoment n m t = (gaussian n x.histogram t : Rat) := by
  obtain ⟨x,hx,rfl,rfl,_,_,hb,_,hs,ht⟩ := mixed_checks (n:=n) (m:=m)
    (by omega) (by omega) (by omega)
  exact ⟨x,hx,rfl,rfl,hb.2.2.2.2.2.2.trans (ite_eq_left h),hb.2.2.1,hs,ht⟩

/-- The rank r runs from 1 to 8 and m is 0 or 1. The elementary
base has r factors of order four, with first square coordinate 2m. -/
theorem elementary_checks {r m : Nat} (hl : 1 ≤ r) (hr : r ≤ 8) (hm : m ≤ 1) :
    ∃ y ∈ degrees, ∃ x ∈ samples, y.r=r ∧ y.m=m ∧ x.n=r-m ∧ x.m=m ∧
      y.matches x ∧ x.momentOK ∧ x.typesOK ∧ x.binsOK ∧
      y.total = y.count ∧ (y.numerator : Rat)/y.denominator = (y.num : Rat)/y.den ∧
      newtonSum x.n x.moments (x.n+1) = ((good r (r-m) * 2^(r-m) : Nat) : Int) := by
  have h : (r,m) ∈ elementaryGrid := by
    refine List.mem_flatMap.mpr ⟨r-1,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨m,List.mem_range.mpr (by omega),?_⟩⟩
    exact Prod.ext (by dsimp;omega) rfl
  rw [← grids.2.1] at h
  obtain ⟨y,hy,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp degrees_all y hy)
  have hu := of_decide_eq_true h
  obtain ⟨a,b,_,_,c,_,_,_,_,_,e,f⟩ := of_decide_eq_true h
  have d : x.n=y.r-y.m := by omega
  obtain ⟨mt,ty,bi⟩ := checked x hx
  refine ⟨y,hy,x,hx,rfl,rfl,d,b,hu,mt,ty,bi,c,by rw [e,f],?_⟩
  rw [bi.2.2.2.2.2.1,ty.2.1,a,d]

end Dicyclic.MixedChecks

end
section -- MixedChecksDirect

/-! Recover the actual subgroups, their indices and the size of the
intersection with the doubles from the exhaustive integer tests. -/
namespace Dicyclic.MixedChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {n m x y H K : Nat}

theorem fin_sum (r : Nat) (f : Nat → Nat) :
    (finDom r).sum (fun i => f i.val) = ((List.range r).map f).sum := by
  have h : (List.finRange r).map Fin.val = List.range r := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [← h,List.map_map]
  rfl

theorem represented_count (d : Domain (Coordinates n m)) (h : closed n m H = true) :
    sz d (represented n m H) = (elems n m H).length := by
  have he : sz (finDom (order n m)) (fun i => H.testBit i.val = true) =
      sz d (represented n m H) := by
    refine KernelFlags.size_map _ _ (fun i => decode n m i.val)
      (fun i hi => ⟨i.val,hi,rfl⟩)
      (fun x y _ _ he => Fin.ext (decode_inj x.isLt y.isLt he)) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,bit_bound h hx⟩,hx,rfl⟩
  rw [← he,sz]
  have hs (l : List Nat) :
      (l.map (fun i => if H.testBit i then 1 else 0)).sum = (l.filter H.testBit).length := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : H.testBit a <;> simp [h,ih,Nat.add_comm]
  refine Eq.trans ?_ ((fin_sum (order n m) (fun i => if H.testBit i then 1 else 0)).trans (hs _))
  apply Domain.congr
  intro i
  by_cases hh : H.testBit i.val = true <;> simp [ind,hh]

theorem represented_index (d : Domain (Coordinates n m)) (h : closed n m H = true) :
    index n m H = d.card / sz d (represented n m H) := by
  have ht : OfType (Coordinates n m) n m := ⟨id,fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := type_sizes d ht
  rw [index,order,represented_count d h,h₂,h₁,← Nat.pow_add,show 2*n+m=n+(n+m) by omega]

theorem shift_bound (m : Nat) (hx : x < 2^n) : x <<< n < order n m := by
  rw [Nat.shiftLeft_eq]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _))
  rw [← Nat.pow_add,order]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sum_bit (h : closed n m H = true) (k : closed n m K = true) (hx : x < 2^n) :
    translate n m H (x <<< n) &&& K ≠ 0 ↔
      SumMem (represented n m H) (represented n m K) (decode n m (x <<< n)) := by
  rw [contains_double]
  constructor
  · rintro ⟨y,hy,hk⟩
    have hu : represented n m H (decode n m y) := ⟨y,(List.mem_filter.mp hy).2,rfl⟩
    have hv : represented n m K (decode n m y + decode n m (x <<< n)) :=
      ⟨_,hk,decode_add ..⟩
    exact ⟨_,_,(represented_base h).neg hu,hv,by grind⟩
  · rintro ⟨a,b,ha,hb,he⟩
    obtain ⟨y,hy,hv⟩ := (represented_base h).neg ha
    refine ⟨y,closed_bit h hy,?_⟩
    rw [← represented_bit k (plus_bound (bit_bound h hy) (shift_bound m hx)),
      decode_add,hv,← he,show -a+(a+b)=b by grind]
    exact hb

theorem sigma_fin (r : Nat) (f : Nat → Nat) :
    Bounds.sigma r f = (finDom r).sum (fun i => f i.val) := by
  rw [fin_sum]
  induction r with
  | zero => rfl
  | succ r ih => rw [Bounds.sigma,ih,List.range_succ,List.map_append,List.sum_append];simp

theorem represented_defect (d : Domain (Coordinates n m))
    (h : closed n m H = true) (k : closed n m K = true) :
    defect n m H K = n - Nat.log2 (sz d (fun a => rangeTwo a ∧
      SumMem (represented n m H) (represented n m K) a)) := by
  rw [defect,sigma_fin]
  apply congrArg (fun u => n - Nat.log2 u)
  let f (i : Fin (2^n)) := decode n m (i.val <<< n)
  let t := SumMem (represented n m H) (represented n m K)
  have he : sz (finDom (2^n)) (fun i => t (f i)) = sz d (fun a => rangeTwo a ∧ t a) := by
    refine KernelFlags.size_map _ _ f ?_ ?_ ?_
    · intro i hi
      exact ⟨⟨_,trivial,(double_value m i.isLt).symm⟩,hi⟩
    · intro i j _ _ hi
      have e := decode_inj (shift_bound m i.isLt) (shift_bound m j.isLt) hi
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq] at e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e)
    · rintro _ ⟨⟨a,_,rfl⟩,ha⟩
      obtain ⟨i,_,rfl⟩ := decode_onto a
      let u : Fin (2^n) := ⟨i%2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      have e : f u = decode n m i + decode n m i := by rw [← decode_add,doubled]
      exact ⟨u,e.symm ▸ ha,e⟩
  refine Eq.trans ?_ he
  apply Domain.congr
  intro i
  have hh := sum_bit h k i.isLt
  change (if _ then 0 else 1) = if t (f i) then 1 else 0
  by_cases ht : t (f i)
  · rw [ite_eq_left ht,ite_eq_right (hh.mpr ht)]
  rw [ite_eq_right ht,ite_eq_left (Classical.byContradiction (fun hn => ht (hh.mp hn)))]

def directGrid := (List.range 3).flatMap fun n =>
   (List.range (6-2*n)).map fun m => (n,m)

theorem direct_grid : directLists.map (fun z => (z.1,z.2.1)) = directGrid := by decide +kernel

theorem complete_histogram (h : 2*n+m ≤ 5) :
    ∃ hs : List Nat, hs.Nodup ∧
      (∀ H, H ∈ hs ↔ closed n m H = true) ∧
      (∀ U : Coordinates n m → Prop, Base U ↔ ∃ H ∈ hs, represented n m H = U) ∧
      ∃ s ∈ samples, s.n=n ∧ s.m=m ∧
        s.direct = some (directHistogram n m hs) ∧ directHistogram n m hs = s.histogram := by
  have hx : (n,m) ∈ directGrid := List.mem_flatMap.mpr
    ⟨n,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨m,List.mem_range.mpr (by omega),rfl⟩⟩
  rw [← direct_grid] at hx
  obtain ⟨⟨a,b,hs⟩,hz,he⟩ := List.mem_map.mp hx
  obtain ⟨rfl,rfl⟩ : a=n ∧ b=m := Prod.mk.inj he
  have hv := List.all_eq_true.mp lists_valid _ hz
  have ht := coverage _ hz
  simp only [family,Bool.and_eq_true,List.all_eq_true] at hv
  have hf : ∀ H, H ∈ hs ↔ closed a b H = true :=
    fun H => ⟨hv.1.2 H,complete ht hv.1.2⟩
  refine ⟨hs,(ascending hv.1.1).imp (fun h => Nat.ne_of_lt h),hf,?_,?_⟩
  · intro U
    constructor
    · intro hu
      obtain ⟨H,hc,hH⟩ := represented_onto hu
      exact ⟨H,(hf _).mpr hc,hH⟩
    · rintro ⟨H,hH,rfl⟩
      exact represented_base ((hf _).mp hH)
  obtain ⟨s,hs',he⟩ := List.any_eq_true.mp (List.all_eq_true.mp tests _ hz)
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨⟨hn,hm⟩,hd⟩ := he
  have hs'₂ : 2*s.n+s.m ≤ 5 := by omega
  have he' := (checked s hs').2.2.2.2.2.2.2.2
  rw [ite_eq_left hs'₂] at he'
  exact ⟨s,hs',hn,hm,hd,Option.some.inj (hd.symm.trans he')⟩

end
end Dicyclic.MixedChecks

end
