module

public import Foundations

@[expose] public section
section -- Newton

/-! Gaussian binomial expansion of the probability generating function.
The row recursion is [n+1,t] = 2^t [n,t] + [n,t-1]. -/
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]

def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t

theorem above (n t : Nat) (h : n < t) : (g n t : R) = 0 := by
  induction n generalizing t with
  | zero => cases t with
    | zero => omega
    | succ t => rfl
  | succ n ih => cases t with
    | zero => omega
    | succ t =>
      rw [g, ih (t+1) (by omega), ih t (by omega)]
      grind

def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)

def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t

theorem step (z : R) (n t : Nat) :
    eval z (n+1) (t+1) = z*eval z n t + 2^t * g n t * factor z t := by
  induction t with
  | zero => cases n <;> simp only [eval, g, factor] <;> grind
  | succ t ih =>
    rw [eval, ih, g, show eval z n (t+1) = eval z n t + g n t * factor z t by rfl, factor]
    grind

theorem expansion (z : R) (n : Nat) : eval z n (n+1) = z^n := by
  induction n with
  | zero => simp only [eval, g, factor]; grind
  | succ n ih =>
    rw [step z n (n+1), ih, above n (n+1) (by omega)]
    grind

end Dicyclic.Newton

end
section -- Bounds

/-!
Positive series truncated at L = 7. All summands are computed by the
Lean kernel, with no input tables. The coordinates j and J are shifted
up by 7. The outer sum uses p = j + J and l = a + b where a, b are
flag gaps, so its signed displacement is p − 14 − s − e.

Write P(n) = odd(n) / 2^tri(n). Each flag weight has common denominator
W. Each kernel summand has denominator K. This is checked in weight_exact,
summand_exact and tail_exact. The four certificates compare integers after
clearing the common scale W²K. The analytic majorant on the omitted tails
and the identification with the group probabilities are separate steps.
-/

namespace Dicyclic.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)

def tri (n : Nat) := n*(n+1)/2

/-- Number of binary r by c matrices spanning a fixed nonzero vector.
The r = 0 row is a dummy value multiplied by zero. Expose the first
column, separating zero, the specified vector, and all other choices.
The last case lifts every remaining column in two ways. -/
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c

def W := 2^112 * odd 14
def K := 2^1500 * odd 23 * odd 23
def scale := W * W * K

def exponent (s e j a : Nat) : Nat :=
  let x := j - a
  (x*x + j*j + 84 + 14*s + 7*e) - (13+s)*x - (13+s+e)*j

def weight (s e j a : Nat) : Nat :=
  2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)

/-- Group flag pairs by p and l, reconstructing J = p − j, b = l − a. -/
def mass (s e p l : Nat) : Nat :=
  sigma (p+1) fun j =>
    if j ≤ 14 ∧ p-j ≤ 14 then
      sigma (l+1) fun a =>
        if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0
    else 0

def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))

def subtotal (s e p : Nat) (top : Bool) : Nat :=
  sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)

def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)

def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))

def bracket (s e target : Nat) : Prop :=
  target * (truncated s e false + tail) < truncated s e true * 10^12 ∧
  (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false


/-- Every odd denominator product divides its larger counterpart. -/
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact Nat.dvd_refl _
    · rw [odd]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

private theorem checked {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases eq : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)

private theorem offsets :
    allBelow 2 (fun s => allBelow 2 (fun e => allBelow 15 (fun j => allBelow (j+1)
      (fun a => decide ((exponent s e j a : Int) = signed s e j a ∧
        exponent s e j a ≤ 112))))) = true := by decide +kernel

/-- Shifted natural coordinates encode exactly the signed exponent. -/
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by
  have h := checked (i := s) offsets (by omega)
  have h' := checked (i := e) h (by omega)
  have h'' := checked (i := j) h' (by omega)
  exact of_decide_eq_true (checked (i := a) h'' (by omega))

theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by
  have h := (exponent_correct hs he hj ha).2
  have hd := odd_div (Nat.le_trans ha hj)
  have hp := Nat.pow_sub_mul_pow 2 (show exponent s e j a ≤ 112 + tri a by omega)
  unfold weight W
  rw [Nat.mul_right_comm _ (odd 14 / odd a), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23)
    (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) :
    ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) *
      2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by
  have hrc := Nat.mul_le_mul hr hc
  have hhk : h*k ≤ 161 := by
    rcases ht with ht | ht
    · exact Nat.mul_le_mul ht hk
    · have := Nat.mul_le_mul hh ht
      omega
  have hp := Nat.pow_sub_mul_pow 2
    (show h*k+k+r*c ≤ 1500 + tri h + tri k by omega)
  have hd := odd_div (show h ≤ 23 by omega)
  have hd' := odd_div hk
  rw [Nat.mul_assoc _ (2^(1500 + tri h + tri k - (h*k+k+r*c))) _, hp, Nat.pow_add,
      Nat.pow_add]
  unfold K
  calc
    _ = (odd 23 / odd h * odd h) * (odd 23 / odd k * odd k) * b *
        2^1500 * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [hd, hd']; ac_rfl

theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by
  omega

theorem tail_exact :
    tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by decide +kernel

theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by
  obtain ⟨hh, hk, hr, hc, hm⟩ := bounds hs he hp hl ht
  exact kernel_exact hh hk hr hc hm

/-- Window for an arbitrary rational ratio a/b in units of 10⁻¹². -/
def window (target a b : Nat) :=
  target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b

/-- Arbitrary rational tail increments bounded by the proposed majorant.
This is a conditional arithmetic implication only. -/
theorem enclosure {s e target : Nat} (valid : bracket s e target)
    (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) :
    window target (truncated s e true*d + a) (truncated s e false*d + b) := by
  obtain ⟨lo, hi⟩ := valid
  have l := Nat.mul_lt_mul_of_pos_right lo hd
  have u := Nat.mul_lt_mul_of_pos_right hi hd
  constructor
  · calc
      _ ≤ target * (truncated s e false*d + tail*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
      _ = target * (truncated s e false + tail) * d := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ < _ := l
      _ = truncated s e true*d * 10^12 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      _ ≤ (truncated s e true*d + tail*d) * 10^12 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)
      _ = (truncated s e true + tail) * 10^12 * d := by rw [← Nat.add_mul]; ac_rfl
      _ < _ := u
      _ = (target+1) * (truncated s e false*d) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d)
    (hxy : y < x) : c*b < a*d := by
  have hb : 0 < b := by
    have h' := h.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  have hd : 0 < d := by
    have h' := g.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^12)
  calc
    _ = c*10^12*b := by ac_rfl
    _ < (y+1)*d*b := Nat.mul_lt_mul_of_pos_right g.2 hb
    _ ≤ x*d*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
    _ = x*b*d := by ac_rfl
    _ < a*10^12*d := Nat.mul_lt_mul_of_pos_right h.1 hd
    _ = _ := by ac_rfl

theorem even_zero : bracket 0 0 641282638668 := by unfold bracket; decide +kernel
theorem odd_zero : bracket 1 0 640855225347 := by unfold bracket; decide +kernel
theorem even_nonzero : bracket 0 1 644055151948 := by unfold bracket; decide +kernel
theorem odd_nonzero : bracket 1 1 644055151948 := by unfold bracket; decide +kernel

/-- The two zero-square truncations stay strictly separated for all
rational perturbations in the allowed error ranges. -/
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) :
    (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) <
      (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) :=
  separated (enclosure even_zero a b m hm ha hb) (enclosure odd_zero c d n hn hc hd)
    (by decide)

end Dicyclic.Bounds

end
section -- MixedBase

/-! Positive series with m = 2d. The offset coordinates are shifted up by six.
The two flag sums p and v range from 0 to 24. For each pair of sums the
intersection variables h and k are determined by t = min(h,k).
All comparisons use integer arithmetic in the kernel. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24000

def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d

def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i

def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)

def block (s d p v : Nat) : Nat :=
  sigma (p+1) fun i =>
    if i ≤ 12 ∧ p-i ≤ 12 then
      sigma (v+1) fun j =>
        if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then
          wt s d i j * wt s d (p-i) (v-j) else 0
    else 0

def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)

def series (s d : Nat) (top : Bool) :=
  sigma 25 fun p => sigma 25 fun v =>
    block s d p v * sigma 7 (fun t => term s d p v t top)

def errorD (d : Nat) :=
  512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))

def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)

end Dicyclic.Mixed

end
section -- MixedScale

/-! Identify the unsigned terms of the even-multiplicity certificate.
No bound on d is needed for clearing denominators. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds

theorem energy_exact {s i : Nat} (hs : s ≤ 1) (hi : i ≤ 12) :
    (energy s i : Int) = ((i:Int)-6)*(i-6+1-s) ∧ energy s i ≤ 42 := by
  have h : ∀ s : Fin 2, ∀ i : Fin 13, (energy s.val i.val : Int) =
      ((i.val:Int)-6)*((i.val:Int)-6+1-s.val) ∧ energy s.val i.val ≤ 42 := by
    decide +kernel
  exact h ⟨s,by omega⟩ ⟨i,by omega⟩

theorem wt_exact {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    wt s d i j * 2^(energy s i + energy s j) * odd (d+j-i) =
    amplitude d * 2^(tri (d+j-i)) := by
  have h1 := (energy_exact hs hi).2
  have h2 := (energy_exact hs hj).2
  have hd := odd_div (show d+j-i ≤ d+12 by omega)
  have hp := Nat.pow_sub_mul_pow 2
    (show energy s i + energy s j ≤ 84 + tri (d+j-i) by omega)
  unfold wt amplitude
  rw [Nat.mul_right_comm _ (odd (d+12) / odd (d+j-i)), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

/-- The numerator and denominator terms differ by the matrix factor. -/
theorem clear (d h k a b : Nat) (hh : h ≤ 19) (hk : k ≤ 19)
    (ha : a ≤ power d) :
    ((odd 19 / odd h)*(odd 19 / odd k)*b*2^(power d+tri h+tri k-a)) *
      2^a * odd h * odd k = common d * b * 2^(tri h) * 2^(tri k) := by
  unfold common
  generalize power d = L at *
  have hp := Nat.pow_sub_mul_pow 2 (show a ≤ L+tri h+tri k by omega)
  rw [Nat.mul_assoc _ (2^(L+tri h+tri k-a)) _, hp, Nat.pow_add, Nat.pow_add]
  calc
    _ = (odd 19 / odd h * odd h) * (odd 19 / odd k * odd k) * b *
        2^(L) * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [odd_div hh, odd_div hk]; ac_rfl

theorem dimensions {s d i j u v t : Nat} (hs : s ≤ 1) (hj : j ≤ 12)
    (hv : v ≤ 12) (ht : t ≤ 6) (hi : i ≤ d+j) (hu : u ≤ d+v) :
    let h := t + (j+v-(12+s))
    let k := t + (12+s-(j+v))
    h ≤ 19 ∧ k ≤ 19 ∧ (h+2*d+12+s-(i+u)) = k+(d+j-i)+(d+v-u) := by
  omega

theorem evaluated {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) :
    let h := t + (v-(12+s))
    let k := t + (12+s-v)
    let c := h+2*d
    let r := c+12+s-p
    term s d p v t true * 2^(h*k+k+r*c) * odd h * odd k =
      common d * (2^(r*c)+(2^k-1)*hit r c) * 2^(tri h) * 2^(tri k) ∧
    term s d p v t false * 2^(h*k) * odd h * odd k =
      common d * 2^(tri h) * 2^(tri k) := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hh : h ≤ 19 := by unfold h; omega
  have hk : k ≤ 19 := by unfold k; omega
  have rc := Nat.mul_le_mul (show r ≤ 2*d+32 by unfold r c; omega)
      (show c ≤ 2*d+19 by unfold c; omega)
  rw [Nat.mul_comm (2*d+32) (2*d+19)] at rc
  have small := Nat.mul_le_mul hh hk
  have large : h*k+k+r*c ≤ power d := by unfold power; omega
  constructor
  · exact clear d h k _ _ hh hk large
  · have eq := clear d h k (h*k) 1 hh hk (by omega)
    simp only [Nat.mul_one] at eq
    exact eq

theorem tail_scaled (d : Nat) :
    errorD d * 2^49 = 512 * (432 * 2^7 + 81) * scaleD d := by
  have dv (n : Nat) (hn : n ≤ 84) : scaleD d / 2^n * 2^n = scaleD d := by
    apply Nat.div_mul_cancel
    unfold scaleD amplitude
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hn)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _)
        (Nat.dvd_mul_right _ _)))
  have h := dv 42 (by decide)
  have g := dv 49 (by decide)
  unfold errorD
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 81, g, Nat.mul_assoc 432,
      show (2:Nat)^49 = 2^42 * 2^7 by decide, ← Nat.mul_assoc (scaleD d / 2^42), h]
  rw [Nat.mul_assoc 512, Nat.add_mul, Nat.mul_assoc 432, Nat.mul_comm (2^7)]
end Dicyclic.Mixed

end
section -- Tails

/-!
Rational truncations for the positive series of §6. The partial sums use
symmetric lists for the four signed coordinates and a nonnegative list for
the last one. Bounds on *every* larger box give bounds on the sum represented
by its lower cut, without needing a library of real analysis.
-/
namespace Dicyclic.Tails

set_option maxHeartbeats 600000

def q (n : Nat) : Rat := (1/2 : Rat)^n

@[simp] theorem q_zero : q 0 = 1 := by simp [q]
theorem q_step (n : Nat) : q (n+1) = q n * (1/2) := Rat.pow_succ _ _
theorem q_pos (n : Nat) : 0 < q n := Rat.pow_pos (by decide +kernel)
theorem q_nn (n : Nat) : 0 ≤ q n := Rat.le_of_lt (q_pos n)

theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [q_step]
    have := q_nn m
    grind

theorem q_one (n : Nat) : q n ≤ 1 := by
  simpa only [q_zero] using q_mono (Nat.zero_le n)

def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))

theorem P_unit (n : Nat) : 0 ≤ P n ∧ P n ≤ 1 := by
  induction n with
  | zero => rw [P]; decide +kernel
  | succ n ih =>
    rw [P]
    have hn : 0 ≤ 1 - q (n+1) := by have := q_one (n+1); grind
    have hu : 1 - q (n+1) ≤ 1 := by have := q_nn (n+1); grind
    exact ⟨Rat.mul_nonneg ih.1 hn, Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hu ih.1) (by rw [Rat.mul_one]; exact ih.2)⟩

theorem P_relative {a b : Nat} (h : a ≤ b) :
    P a * (1 - q a + q b) ≤ P b ∧ P b ≤ P a := by
  induction h with
  | refl => constructor <;> grind
  | @step b _ ih =>
    rw [P]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih.2 (q_nn (b+1))
    have h2 := Rat.mul_nonneg (P_unit b).1 (q_nn (b+1))
    rw [q_step] at h1 h2 ⊢
    grind

theorem P_floor (b : Nat) : 1/4 ≤ P b := by
  cases b with
  | zero => rw [P]; decide +kernel
  | succ n =>
    have h := (P_relative (show 1 ≤ n+1 by omega)).1
    rw [show P 1 = 1/2 by decide +kernel, show q 1 = 1/2 by decide +kernel] at h
    have := q_nn (n+1)
    grind

theorem P_pos (a : Nat) : 0 < P a := by have := P_floor a; grind

def recip (a : Nat) := (P a)⁻¹

theorem recip_pos (a : Nat) : 0 < recip a := Rat.inv_pos.mpr (P_pos a)
theorem recip_nn (a : Nat) : 0 ≤ recip a := Rat.le_of_lt (recip_pos a)
theorem recip_bound (a : Nat) : recip a ≤ 4 := by
  apply Rat.le_of_mul_le_mul_right _ (P_pos a)
  rw [recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos a))]
  have := P_floor a
  grind

/-- Relative reweighting, including all increments of the even multiplicity. -/
theorem recip_pair {a b : Nat} (h : a ≤ b) :
    recip a ≤ recip b ∧ (1 - q a) * recip b ≤ recip a := by
  have ha := P_pos a
  have hb := P_pos b
  have ea : P a * recip a = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)
  have eb : P b * recip b = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  obtain ⟨hl,hu⟩ := P_relative h
  have hlo : P a * (1-q a) ≤ P b := by
    have := Rat.mul_nonneg (P_unit a).1 (q_nn b)
    grind
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← eb]
    exact Rat.mul_le_mul_of_nonneg_right hu (recip_nn b)
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← Rat.mul_assoc]
    apply Rat.le_trans (b := P b * recip b) _ (by rw [eb]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right hlo (recip_nn b)

def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n

def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n

def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f

def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def square (i : Nat) : Rat := q (i*i)
def Z (a : Int) (n : Nat) := sum (signed n) (gauss a)
def Y (n : Nat) := sum (unsigned n) square
def U (n : Nat) := 4 * q (n*(n+1))
def V (n : Nat) := 2 * q ((n+1)*(n+1))

private theorem gauss_each {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) :
    gauss a (n+1) ≤ q (n*(n+1)) ∧ gauss a (-(n+1)) ≤ q (n*(n+1)) := by
  have hv : (0 : Int) ≤ n+1 := by omega
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have h' := Int.mul_le_mul_of_nonneg_left ha' hv
  have hl : ((n*(n+1) : Nat) : Int) ≤ (n+1 : Int)*(n+1+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have hr : ((n*(n+1) : Nat) : Int) ≤ -(n+1 : Int)*(-(n+1)+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  unfold gauss
  constructor <;> apply q_mono <;> omega

private theorem half {a b : Nat} (h : a+1 ≤ b) : q b ≤ q a * (1/2) := by
  rw [← q_step]
  exact q_mono h

theorem gauss_tail {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Z a n + U n ≤ Z a L + U L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show n*(n+1)+1 ≤ (n+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have h1 := gauss_each ha ha' n
    have hz : Z a (n+1) = gauss a (n+1) + (gauss a (-(n+1)) + Z a n) := by
      simp only [Z, signed, sum]
    rw [hz]
    unfold U at *
    grind

theorem square_tail {L n : Nat} (h : L ≤ n) : Y n + V n ≤ Y L + V L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show (n+1)*(n+1)+1 ≤ (n+1+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have hy : Y (n+1) = q ((n+1)*(n+1)) + Y n := by simp only [Y, unsigned, sum, square]
    rw [hy]
    unfold V at *
    grind

theorem gauss_total {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) : Z a n ≤ 3 := by
  by_cases hn : 2 ≤ n
  · have h := gauss_tail ha ha' hn
    have hu : 0 ≤ U n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
    have h0 : Z a 2 + U 2 ≤ 3 := by
      have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel
    grind
  · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have : n = 0 ∨ n = 1 := by omega
    rcases ‹a = -1 ∨ a = 0 ∨ a = 1› with rfl | rfl | rfl <;>
      rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> decide +kernel

theorem square_total (n : Nat) : Y n ≤ 2 := by
  have h := square_tail (Nat.zero_le n)
  have hv : 0 ≤ V n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have h0 : Y 0 + V 0 ≤ 2 := by decide +kernel
  grind

/-- Expose the first column. Combine the two exceptional columns into
one term of weight 2 q(R+1) and the other columns into weight 1-q(R). -/
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c

def factor (k r c : Nat) := q k + (1 - q k) * probability r c

theorem probability_unit (r c : Nat) : 0 ≤ probability r c ∧ probability r c ≤ 1 := by
  induction c generalizing r with
  | zero => cases r <;> rw [probability] <;> decide +kernel
  | succ c ih =>
    cases r with
    | zero => rw [probability]; decide +kernel
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      have hn : 0 ≤ 1 - q r := by have := q_one r; grind
      have h1 := Rat.mul_nonneg hn h.1
      have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
      have h3 := Rat.mul_nonneg (q_nn r) h'.1
      have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
      have h5 := q_nn r
      rw [probability, q_step]
      grind

theorem factor_unit (k r c : Nat) : 0 ≤ factor k r c ∧ factor k r c ≤ 1 := by
  have h := probability_unit r c
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have h1 := Rat.mul_nonneg hn h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have h3 := q_nn k
  unfold factor
  grind

/-- A single common increment of both matrix dimensions. -/
theorem first_column (r c : Nat) :
    probability (r+1) (c+1) ≤ probability r c + q r ∧
    probability r c ≤ probability (r+1) (c+1) + q r := by
  have h := probability_unit r c
  have h' := probability_unit (r+1) c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  have h3 := Rat.mul_nonneg (q_nn r) h'.1
  have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
  have h5 := q_nn r
  rw [probability, q_step]
  grind

theorem diagonal (r c t : Nat) :
    probability (r+t) (c+t) + 2*q (r+t) ≤ probability r c + 2*q r ∧
    probability r c + 2*q (r+t) ≤ probability (r+t) (c+t) + 2*q r := by
  induction t with
  | zero => simp only [Nat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ t ih =>
    have := first_column (r+t) (c+t)
    rw [← Nat.add_assoc, ← Nat.add_assoc, q_step]
    grind

def eps := q 50
def slack := 1 - q 20

theorem factor_shift (k r c t : Nat) (hr : 52 ≤ r) :
    factor k (r+t) (c+t) ≤ factor k r c + eps ∧
    factor k r c ≤ factor k (r+t) (c+t) + eps := by
  have h := diagonal r c t
  have hq := q_nn (r+t)
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have hl := Rat.mul_le_mul_of_nonneg_left h.1 hn
  have hu := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have hg := Rat.mul_nonneg hn hq
  have hk := Rat.mul_nonneg (q_nn k) (q_nn r)
  have h1 := q_mono hr
  have h2 : 2*q 52 ≤ eps := by decide +kernel
  unfold factor
  grind

theorem slack_pair {a b : Nat} (ha : 20 ≤ a) (h : a ≤ b) :
    recip a ≤ recip b ∧ slack * recip b ≤ recip a := by
  have h1 := recip_pair h
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_mono ha) (recip_nn b)
  unfold slack
  grind


variable {α : Type}

theorem sum_nonneg (xs : List α) {f : α → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => rw [sum]; exact Rat.le_refl
  | cons a xs ih =>
    rw [sum]
    exact Rat.add_nonneg (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sum_mono (xs : List α) {f g : α → Rat} (h : ∀ i ∈ xs, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp only [sum]; exact Rat.le_refl
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [sum]
    grind

theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => a * f x) = a * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.mul_add]

theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => f x * a) = sum xs f * a := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.add_mul]

theorem sum_sub (xs : List α) (f g : α → Rat) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp only [sum]; decide +kernel
  | cons x xs ih => rw [sum, sum, sum, ih]; grind

theorem signed_mono {L n : Nat} (h : L ≤ n) {f : Int → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ sum (signed n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    have hp2 := hp (-(n+1))
    simp only [signed, sum]
    grind

theorem unsigned_mono {L n : Nat} (h : L ≤ n) {f : Nat → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (unsigned L) f ≤ sum (unsigned n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    simp only [unsigned, sum]
    grind

abbrev Kernel := Int → Int → Int → Int → Nat → Rat

def box (n : Nat) (f : Kernel) :=
  sum (signed n) fun i => sum (signed n) fun j =>
  sum (signed n) fun u => sum (signed n) fun v =>
  sum (unsigned n) fun b => f i j u v b

theorem box_sub (n : Nat) (f g : Kernel) :
    box n (fun i j u v b => f i j u v b - g i j u v b) = box n f - box n g := by
  simp only [box, sum_sub]

theorem box_left (n : Nat) (a : Rat) (f : Kernel) :
    box n (fun i j u v b => a * f i j u v b) = a * box n f := by
  simp only [box, sum_left]

theorem box_cmp (n : Nat) {f g : Kernel}
    (h : ∀ i ∈ signed n, ∀ j ∈ signed n, ∀ u ∈ signed n, ∀ v ∈ signed n,
      ∀ b ∈ unsigned n, f i j u v b ≤ g i j u v b) : box n f ≤ box n g := by
  unfold box
  exact sum_mono _ fun i hi => sum_mono _ fun j hj => sum_mono _ fun u hu =>
    sum_mono _ fun v hv => sum_mono _ fun b hb => h i hi j hj u hu v hv b hb

theorem box_mono {f : Kernel} {L n : Nat} (h : L ≤ n)
    (hp : ∀ i j u v b, 0 ≤ f i j u v b) : box L f ≤ box n f := by
  unfold box
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun j _ =>
    sum_nonneg _ fun u _ => sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro i _
  apply Rat.le_trans (signed_mono h fun j => sum_nonneg _ fun u _ =>
    sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro j _
  apply Rat.le_trans (signed_mono h fun u => sum_nonneg _ fun v _ =>
    sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro u _
  apply Rat.le_trans (signed_mono h fun v => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro v _
  exact unsigned_mono h (hp i j u v)

/-- Exact product majorant: two flag-gap and two intersection denominators. -/
def major (a c : Int) : Kernel := fun i j u v b =>
  256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))

theorem major_exact (a c : Int) (n : Nat) :
    box n (major a c) = 256 * (Z a n * (Z c n * (Z a n * (Z c n * Y n)))) := by
  simp only [box, major, Z, Y, sum_left, sum_right]


theorem prod_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a*c ≤ b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
      (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private structure Range (l n M E : Rat) : Prop where
  nn : 0 ≤ l
  pos : 0 ≤ n
  hi : n ≤ M
  lo : l ≤ M
  err : n - l ≤ E
  em : 0 ≤ E

private theorem Range.mul {l n M E l' n' M' E' : Rat}
    (h : Range l n M E) (g : Range l' n' M' E') :
    Range (l*l') (n*n') (M*M') (E*M' + M*E') := by
  have hm := Rat.le_trans h.pos h.hi
  have gm := Rat.le_trans g.pos g.hi
  refine ⟨Rat.mul_nonneg h.nn g.nn, Rat.mul_nonneg h.pos g.pos,
    prod_le h.pos g.pos h.hi g.hi, prod_le h.nn g.nn h.lo g.lo, ?_,
    Rat.add_nonneg (Rat.mul_nonneg h.em gm) (Rat.mul_nonneg hm g.em)⟩
  have hl := Rat.mul_le_mul_of_nonneg_right h.err g.pos
  have hr := Rat.mul_le_mul_of_nonneg_left g.err h.nn
  have h1 := Rat.mul_le_mul_of_nonneg_left g.hi h.em
  have h2 := Rat.mul_le_mul_of_nonneg_right h.lo g.em
  grind

private theorem zRange {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Range (Z a L) (Z a n) 3 (U L) := by
  have hu (b : Nat) : 0 ≤ U b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hz (b : Nat) : 0 ≤ Z a b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hz _, hz _, gauss_total ha ha' n, gauss_total ha ha' L, ?_, hu _⟩
  have ht := gauss_tail ha ha' h
  have := hu n
  grind

private theorem yRange {L n : Nat} (h : L ≤ n) : Range (Y L) (Y n) 2 (V L) := by
  have hv (b : Nat) : 0 ≤ V b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hy (b : Nat) : 0 ≤ Y b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hy _, hy _, square_total n, square_total L, ?_, hv _⟩
  have ht := square_tail h
  have := hv n
  grind

def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))

theorem major_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) :
    box n (major a c) - box L (major a c) ≤ tail L := by
  have x := zRange ha ha' h
  have y := zRange hc hc' h
  have e := (x.mul (y.mul (x.mul (y.mul (yRange h))))).err
  rw [major_exact, major_exact]
  unfold U V at e
  unfold tail
  grind

theorem dominated_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) {f : Kernel}
    (hf : ∀ i j u v b, f i j u v b ≤ major a c i j u v b) :
    box n f ≤ box L f + tail L := by
  have hh := box_mono (f := fun i j u v b => major a c i j u v b - f i j u v b)
    h (fun i j u v b => (Rat.le_iff_sub_nonneg _ _).mp (hf i j u v b))
  rw [box_sub, box_sub] at hh
  have he := major_tail ha ha' hc hc' h
  grind


/-- Parameters d=0 give §6.1 and e=0 gives §6.2. The short
multiplicity is 2*d+e and the parity is s. -/
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1

namespace Params

variable (p : Params)

def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance

def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def rows (i j u v : Int) (b : Nat) := p.k j v b + p.gap i j + p.gap u v
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def F (i j u v : Int) (b : Nat) :=
  factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)

def bare (i j u v : Int) (b : Nat) :=
  gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v *
    (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))

def mass (i j u v : Int) (b : Nat) :=
  if p.ok i j ∧ p.ok u v then
    p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v))
  else 0

def kernel (top : Bool) : Kernel := fun i j u v b =>
  if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b

def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)

theorem bare_nn (i j u v : Int) (b : Nat) : 0 ≤ p.bare i j u v b := by
  unfold bare gauss
  repeat' first | apply Rat.mul_nonneg | apply q_nn | apply recip_nn

theorem mass_nn (i j u v : Int) (b : Nat) : 0 ≤ p.mass i j u v b := by
  unfold mass
  split
  · exact Rat.mul_nonneg (p.bare_nn i j u v b) (Rat.mul_nonneg (recip_nn _) (recip_nn _))
  · exact Rat.le_refl

theorem kernel_unit (top : Bool) (i j u v : Int) (b : Nat) :
    0 ≤ p.kernel top i j u v b ∧ p.kernel top i j u v b ≤ p.mass i j u v b := by
  have hn := p.mass_nn i j u v b
  have hf : 0 ≤ p.F i j u v b ∧ p.F i j u v b ≤ 1 := factor_unit _ _ _
  cases top with
  | false => exact ⟨hn, Rat.le_refl⟩
  | true =>
    have hh := Rat.mul_le_mul_of_nonneg_left hf.2 hn
    rw [Rat.mul_one] at hh
    exact ⟨Rat.mul_nonneg hn hf.1, hh⟩

theorem mass_dom (i j u v : Int) (b : Nat) :
    p.mass i j u v b ≤ major p.A p.C i j u v b := by
  have hg (a x : Int) : 0 ≤ gauss a x := q_nn _
  have g : 0 ≤ gauss p.A i * (gauss p.C j * (gauss p.A u * gauss p.C v)) :=
    Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (hg _ _)))
  have hb : 0 ≤ square b := q_nn _
  have hk : q (p.h j v b * p.k j v b) ≤ square b :=
    q_mono (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hr (m n : Nat) : recip m * recip n ≤ 16 := by
    have hh := prod_le (recip_nn _) (recip_nn _) (recip_bound m) (recip_bound n)
    exact Rat.le_trans hh (by decide +kernel)
  have hm := Rat.mul_le_mul_of_nonneg_left hk g
  unfold mass
  split
  · have h1 := Rat.mul_le_mul_of_nonneg_left (hr (p.gap i j) (p.gap u v)) (p.bare_nn i j u v b)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr (p.h j v b) (p.k j v b))
      (Rat.mul_nonneg g (q_nn (p.h j v b * p.k j v b)))
    unfold bare at h1 ⊢
    unfold major
    grind
  · unfold major
    have := Rat.mul_nonneg g hb
    grind

theorem partial_mono {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top L ≤ p.partialSum top n :=
  box_mono h fun i j u v b => (p.kernel_unit top i j u v b).1

theorem partial_tail {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  have hs := p.hs
  have he := p.he
  apply dominated_tail (a := p.A) (c := p.C) (by unfold A; omega) (by unfold A; omega)
    (by unfold C; omega) (by unfold C; omega) h
  exact fun i j u v b => Rat.le_trans (p.kernel_unit top i j u v b).2 (p.mass_dom i j u v b)

end Params


theorem tail_pos (L : Nat) : 0 < tail L := by
  have h := q_pos (L*(L+1))
  have k := q_pos ((L+1)*(L+1))
  unfold tail
  grind

theorem tail_decay (n : Nat) : tail n * ((n : Rat)+1) ≤ 262656 := by
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have h2 : n ≤ n*(n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h3 : n ≤ (n+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hd : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  have hl := Rat.mul_le_mul_of_nonneg_right (q_mono h2) hd
  have hr := Rat.mul_le_mul_of_nonneg_right (q_mono h3) hd
  unfold tail
  grind

theorem tail_small (x : Rat) (hx : 0 < x) :
    ∃ L : Nat, ∀ n, L ≤ n → tail n < x := by
  let L := (262656 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((262656 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (262656 / x)
  have h : 262656 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have hd := tail_decay n
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

namespace Params

variable (p : Params)

theorem denom_pos (n : Nat) : 0 < p.partialSum false n := by
  have h : 0 < p.partialSum false 0 := by
    have h0 : p.ok 0 0 := by unfold ok; omega
    simp only [partialSum, box, signed, unsigned, sum, kernel, Bool.false_eq_true,
      ↓reduceIte, mass, h0, and_self, Rat.add_zero]
    unfold bare gauss
    repeat' first | apply Rat.mul_pos | apply q_pos | apply recip_pos
  have := p.partial_mono (Nat.zero_le n) false
  grind

theorem unit (n : Nat) : 0 ≤ p.partialSum true n ∧ p.partialSum true n ≤ p.partialSum false n := by
  constructor
  · unfold partialSum box
    exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => (p.kernel_unit true i j u v b).1
  · exact box_cmp n fun i _ j _ u _ v _ b _ => (p.kernel_unit true i j u v b).2

theorem all_boxes (top : Bool) (L n : Nat) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  cases Nat.le_total L n with
  | inl h => exact p.partial_tail h top
  | inr h =>
    have := p.partial_mono h top
    have := tail_pos L
    grind

/-- Lower Dedekind cut of the ratio of the two suprema: the numerator
has a partial sum above x times a positive upper bound for the denominator.
This definition does not refer to the truncation error estimate. -/
def meanCut (x : Rat) : Prop :=
  ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧
    x * b < p.partialSum true n

def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L

theorem lower_mem {x : Rat} {L : Nat} (hx : x < p.lower L) : p.meanCut x := by
  have hd := p.denom_pos L
  have ht := tail_pos L
  have hb : 0 < p.partialSum false L + tail L := by grind
  exact ⟨L, _, hb, p.all_boxes false L, (Rat.lt_div_iff hb).mp hx⟩

theorem upper_bound {x : Rat} (hx : p.meanCut x) (L : Nat) : x < p.upper L := by
  obtain ⟨n,b,hb,hu,hx⟩ := hx
  have hd := p.denom_pos L
  have ha := p.all_boxes true L n
  have ht := tail_pos L
  apply (Rat.lt_div_iff hd).mpr
  cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
  | inl h =>
    have := Rat.mul_le_mul_of_nonneg_left (hu L) h
    grind
  | inr h =>
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    have := (p.unit L).1
    grind

/-- Exhaustion by finite enclosures is exact as a statement about cuts. -/
theorem mean_iff (x : Rat) :
    p.meanCut x ↔ ∃ L, x < p.lower L := by
  refine ⟨?_, fun ⟨_,hx⟩ => p.lower_mem hx⟩
  rintro ⟨n,b,hb,hu,hx⟩
  have ht : 0 < p.partialSum true n - x*b := by grind
  cases (Rat.le_total : x ≤ 0 ∨ 0 ≤ x) with
  | inl h =>
    refine ⟨n, (Rat.lt_div_iff (by have := p.denom_pos n; have := tail_pos n; grind)).mpr ?_⟩
    have h0 := (p.unit n).1
    have hd := p.denom_pos n
    have ht := tail_pos n
    by_cases hz : x = 0
    · subst x; grind
    · have hz' : x < 0 := Rat.lt_of_le_of_ne h hz
      have := Rat.mul_lt_mul_of_pos_right hz'
        (show 0 < p.partialSum false n + tail n by grind)
      grind
  | inr h =>
    have hpos : 0 < x+1 := by grind
    have he : 0 < (p.partialSum true n - x*b) / (x+1) :=
      (Rat.lt_div_iff hpos).mpr (by grind)
    obtain ⟨m, hm⟩ := tail_small _ he
    let L := n+m
    have ht' := (Rat.lt_div_iff hpos).mp (hm L (by unfold L; omega))
    have hg := p.partial_mono (show n ≤ L by unfold L; omega) true
    have h1 := Rat.mul_le_mul_of_nonneg_left (hu L) h
    have h2 := tail_pos L
    have h3 := p.denom_pos L
    refine ⟨L, (Rat.lt_div_iff (by grind)).mpr ?_⟩
    grind

end Params


def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps

theorem slack_pos : 0 < slack := by decide +kernel
theorem rho_ge : 1 ≤ rho := by decide +kernel
theorem loss_pos : 0 ≤ loss := by decide +kernel
theorem loss_small : 1/100000 + 2*loss < 17/1000000 := by decide +kernel

private theorem two_weights {a b u v : Nat} (ha : 20 ≤ a) (hu : 20 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) :
    recip a * recip u ≤ recip b * recip v ∧
    recip b * recip v ≤ rho * (recip a * recip u) := by
  have x := slack_pair ha hab
  have y := slack_pair hu huv
  refine ⟨prod_le (recip_nn _) (recip_nn _) x.1 y.1, ?_⟩
  have sp := Rat.le_of_lt slack_pos
  have z := prod_le (Rat.mul_nonneg sp (recip_nn _)) (Rat.mul_nonneg sp (recip_nn _))
    x.2 y.2
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos slack_pos slack_pos)
  rw [← Rat.mul_assoc _ rho, show slack*slack*rho = 1 by decide +kernel, Rat.one_mul]
  grind

structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a

private theorem local_shift {b b' f f' : Rat} (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ f')
    (h : b ≤ b') (hu : b' ≤ rho * b) (ht : f' ≤ f + eps) (hl : f ≤ f' + eps) :
    Shift (b*f) b (b'*f') b' := by
  refine ⟨h,hu,?_,?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hb
    have h2 := Rat.mul_le_mul_of_nonneg_right h hg
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_trans hb h)
    have h2 := Rat.mul_le_mul_of_nonneg_right hu hf
    grind

private theorem shift_sum (xs : List α) {a b a' b' : α → Rat}
    (h : ∀ i ∈ xs, Shift (a i) (b i) (a' i) (b' i)) :
    Shift (sum xs a) (sum xs b) (sum xs a') (sum xs b') := by
  constructor
  · exact sum_mono xs fun i hi => (h i hi).bd
  · rw [← sum_left]
    exact sum_mono xs fun i hi => (h i hi).bu
  · rw [← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).ad
  · rw [← sum_left, ← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).au

private theorem signed6 (i : Int) (hi : i ∈ signed 6) : -6 ≤ i ∧ i ≤ 6 := by
  simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩

private theorem cell_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d)
    (i j u v : Int) (hi : i ∈ signed 6) (hj : j ∈ signed 6)
    (hu : u ∈ signed 6) (hv : v ∈ signed 6) (b : Nat) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.kernel true i j u v b) (p.kernel false i j u v b)
      (r.kernel true i j u v b) (r.kernel false i j u v b) := by
  let p := centered s 32 hs
  let r := centered s d hs
  have i' := signed6 i hi
  have j' := signed6 j hj
  have u' := signed6 u hu
  have v' := signed6 v hv
  have hp : p.ok i j ∧ p.ok u v := by unfold Params.ok p centered; dsimp; omega
  have hr : r.ok i j ∧ r.ok u v := by unfold Params.ok r centered; dsimp; omega
  have hq : 20 ≤ p.gap i j ∧ 20 ≤ p.gap u v ∧ p.gap i j ≤ r.gap i j ∧
      p.gap u v ≤ r.gap u v := by
    unfold Params.gap p r centered
    dsimp
    omega
  have hw := two_weights hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hx := p.bare_nn i j u v b
  have h1 := Rat.mul_le_mul_of_nonneg_left hw.1 hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hw.2 hx
  have hm : p.mass i j u v b ≤ r.mass i j u v b ∧
      r.mass i j u v b ≤ rho * p.mass i j u v b := by
    simp only [Params.mass, ite_eq_left hp, ite_eq_left hr]
    rw [show r.bare i j u v b = p.bare i j u v b from rfl]
    exact ⟨h1, Rat.le_trans h2 (by rw [← Rat.mul_assoc, Rat.mul_comm _ rho, Rat.mul_assoc]; exact Rat.le_refl)⟩
  let t := 2*(d-32)
  have hrr : 52 ≤ p.rows i j u v b ∧ r.rows i j u v b = p.rows i j u v b + t ∧
      r.cols j v b = p.cols j v b + t := by
    unfold Params.rows Params.cols Params.gap Params.k Params.h p r centered t
    dsimp
    omega
  have hF : r.F i j u v b ≤ p.F i j u v b + eps ∧
      p.F i j u v b ≤ r.F i j u v b + eps := by
    unfold Params.F
    rw [hrr.2.1,hrr.2.2]
    exact factor_shift _ _ _ _ hrr.1
  exact local_shift (p.mass_nn i j u v b) (factor_unit _ _ _).1 (factor_unit _ _ _).1
    hm.1 hm.2 hF.1 hF.2

theorem finite_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.partialSum true 6) (p.partialSum false 6)
      (r.partialSum true 6) (r.partialSum false 6) := by
  dsimp only
  unfold Params.partialSum box
  exact shift_sum _ fun i hi => shift_sum _ fun j hj => shift_sum _ fun u hu =>
    shift_sum _ fun v hv => shift_sum _ fun b _ => cell_shift hs hd i j u v hi hj hu hv b


private theorem compare_lower {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    a / (b+t) ≤ a' / (b'+t) + loss := by
  have hb' := h.bd
  have hd : 0 < b+t := by grind
  have hd' : 0 < b'+t := by grind
  have hz : 0 ≤ a / (b+t) := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.zero_mul]
    exact ha
  have hu : a / (b+t) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.one_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h.bu hz
  have h2 := Rat.mul_le_mul_of_nonneg_left hu
    (Rat.mul_nonneg (show 0 ≤ rho-1 by have := rho_ge; grind) (Rat.le_of_lt hb))
  have h3 := Rat.mul_le_mul_of_nonneg_left (show b ≤ b'+t by grind) loss_pos
  have h4 := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hd)
  have h5 := h.ad
  apply Rat.le_of_mul_le_mul_right _ hd'
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd')]
  unfold loss at h3 ⊢
  grind

private theorem compare_upper {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    (a'+t) / b' ≤ (a+t) / b + loss := by
  have h0 := h.bd
  have hb' : 0 < b' := by grind
  have hz : 0 ≤ (a+t) / b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hle h0)
    (show 0 ≤ rho-1 by have := rho_ge; grind)
  have h3 := h.au
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h1
  apply Rat.le_of_mul_le_mul_right _ hb'
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb')]
  unfold loss
  grind

theorem enclosure_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    p.lower 6 ≤ r.lower 6 + loss ∧ r.upper 6 ≤ p.upper 6 + loss := by
  have h := finite_shift hs hd
  have hu := (centered s 32 hs).unit 6
  have hp := (centered s 32 hs).denom_pos 6
  exact ⟨compare_lower hu.1 hp hu.2 (tail_pos 6) h, compare_upper hu.1 hp hu.2 (tail_pos 6) h⟩

def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)

/-- Transfer from a comparison in the ungrouped 6-box at min(d,32).
The cut on the odd side has a rational upper endpoint whose translate
by 10^{-5} belongs to the even cut. -/
theorem transfer (d : Nat)
    (finite : (odd (min d 32)).upper 6 + 17/1000000 < (even (min d 32)).lower 6) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by
  refine ⟨(odd d).upper 6, fun y hy => (odd d).upper_bound hy 6, (even d).lower_mem (L := 6) ?_⟩
  cases Nat.le_total d 32 with
  | inl h => rw [Nat.min_eq_left h] at finite; grind
  | inr h =>
    rw [Nat.min_eq_right h] at finite
    have he : (even 32).lower 6 ≤ (even d).lower 6 + loss :=
      (enclosure_shift (s := 0) (by decide) h).1
    have ho : (odd d).upper 6 ≤ (odd 32).upper 6 + loss :=
      (enclosure_shift (s := 1) (by decide) h).2
    have := loss_small
    grind


open Dicyclic.Bounds

theorem q_add (a b : Nat) : q (a+b) = q a * q b := by
  induction b with
  | zero => rw [Nat.add_zero, q_zero, Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, q_step, ih, q_step b, Rat.mul_assoc]

theorem q_clear (n : Nat) : ((2^n : Nat) : Rat) * q n = 1 := by
  induction n with
  | zero => rw [q_zero]; decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat, q_step]
    grind

theorem cast_minus {n a : Nat} (h : a ≤ n) : ((n-a : Nat) : Rat) = (n : Rat) - a := by
  have hi := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at hi
  grind

private theorem tri_next (n : Nat) : tri (n+1) = tri n + (n+1) := by
  unfold tri
  rw [show (n+1)*(n+1+1) = n*(n+1)+(n+1)*2 by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega,
    Nat.add_mul_div_right _ _ (by decide)]

theorem P_clear (a : Nat) : (Bounds.odd a : Rat) * q (tri a) = P a := by
  induction a with
  | zero => rw [P]; decide +kernel
  | succ a ih =>
    rw [Bounds.odd, Rat.natCast_mul, cast_minus (show 1 ≤ 2^(a+1) from Nat.two_pow_pos _), Rat.natCast_ofNat,
      tri_next, q_add, P, ← ih]
    have := q_clear (a+1)
    grind

theorem odd_clear (a : Nat) : (Bounds.odd a : Rat) * (q (tri a) * recip a) = 1 := by
  rw [← Rat.mul_assoc, P_clear, recip]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))

theorem hit_clear (r c : Nat) :
    (Bounds.hit r c : Rat) * q (r*c) = probability r c := by
  induction c generalizing r with
  | zero => cases r <;> rw [Bounds.hit, probability] <;> simp
  | succ c ih =>
    cases r with
    | zero => rw [Bounds.hit, probability]; simp
    | succ r =>
      have h2 : 2 ≤ 2^(r+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r+1 by omega)
      rw [Bounds.hit, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
        cast_minus h2, Rat.natCast_ofNat, probability, ← ih, ← ih,
        Nat.mul_succ, q_add]
      have h := q_clear ((r+1)*c)
      have h' := q_clear (r+1)
      have hc := q_clear c
      rw [Nat.succ_mul, q_add] at h ⊢
      rw [q_step] at h' ⊢
      grind


open Dicyclic.Bounds Dicyclic.Mixed

theorem clear_factor {a b c : Rat} (he : a * b = c) {x : Rat} (hx : b * x = 1) :
    a = c * x := by rw [← he, Rat.mul_assoc, hx, Rat.mul_one]

private theorem flag_scale {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind

def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24)
    (ht : t ≤ 6) (top : Bool) :
    (Mixed.term s d p v t top : Rat) = (Mixed.common d : Rat) * cell s d p v t top := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hx := Mixed.evaluated (p := p) d hs hv ht
  cases top with
  | false =>
    have hh : Mixed.term s d p v t false * 2^(h*k) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * 1 * 2^(tri h) * 2^(tri k) := by rw [Nat.mul_one]; exact hx.2
    rw [term_scale hh, Rat.natCast_ofNat, Rat.one_mul]
    simp only [cell, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
    rfl
  | true =>
    have hh : Mixed.term s d p v t true * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * (2^(r*c)+(2^k-1)*Bounds.hit r c) * 2^(tri h) * 2^(tri k) := hx.1
    rw [term_scale hh, Nat.add_assoc, q_add]
    change _ = (Mixed.common d : Rat) * (q (h*k) * (recip h * recip k) * factor k r c)
    rw [← mean_clear]
    grind

def offset (i : Nat) := (i : Int) - 6

def flag (s d i j : Nat) : Rat :=
  gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)

theorem flag_clear {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    (Mixed.wt s d i j : Rat) = (Mixed.amplitude d : Rat) * flag s d i j := by
  have e (m : Nat) (hm : m ≤ 12) :
      Mixed.energy s m = (offset m * (offset m + (1 - (s : Int)))).toNat := by
    have h := (Mixed.energy_exact hs hm).1
    unfold offset
    rw [← Int.add_sub_assoc, ← h, Int.toNat_natCast]
  rw [flag_scale (Mixed.wt_exact hs hi hj d), q_add, e i hi, e j hj]
  rfl


open Dicyclic.Bounds

def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f

theorem R_zero (f : Nat → Rat) : R 0 f = 0 := rfl

theorem R_step (n : Nat) (f : Nat → Rat) : R (n+1) f = R n f + f n := by
  unfold R
  rw [List.range_succ]
  induction List.range n with
  | nil => simp only [sum, List.nil_append, Rat.zero_add, Rat.add_zero]
  | cons i xs ih => simp only [List.cons_append, sum]; rw [ih, Rat.add_assoc]

theorem R_cast (n : Nat) (f : Nat → Nat) :
    (Bounds.sigma n f : Rat) = R n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rw [R_zero, Bounds.sigma]; decide +kernel
  | succ n ih => rw [R_step, Bounds.sigma, Rat.natCast_add, ih]

theorem R_ext (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : R n f = R n g := by
  apply Rat.le_antisymm
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl

theorem R_add (n : Nat) (f g : Nat → Rat) :
    R n (fun i => f i + g i) = R n f + R n g := by
  induction n with
  | zero => simp only [R_zero, Rat.add_zero]
  | succ n ih => rw [R_step, R_step, R_step, ih]; grind

theorem R_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => a * f i) = a * R n f := sum_left _ _ _

theorem R_right (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => f i * a) = R n f * a := sum_right _ _ _

theorem R_nil (n : Nat) : R n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R_step, ih, Rat.add_zero]

theorem R_swap (n m : Nat) (f : Nat → Nat → Rat) :
    R n (fun i => R m (fun j => f i j)) = R m (fun j => R n (fun i => f i j)) := by
  induction n with
  | zero => simp only [R_zero, R_nil]
  | succ n ih =>
    rw [R_step,ih]
    simp only [R_step (n := n), R_add]

theorem R_pad {n m : Nat} (h : n ≤ m) (f : Nat → Rat) :
    R n f = R m (fun i => if i < n then f i else 0) := by
  induction h with
  | refl => exact R_ext n fun i hi => by simp [hi]
  | @step m h ih => rw [R_step, ite_eq_right (Nat.not_lt_of_ge h), Rat.add_zero]; exact ih

theorem R_delta {n k : Nat} (h : k < n) (f : Nat → Rat) :
    R n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [R_step]
    by_cases h0 : n = k
    · subst n
      rw [ite_eq_left rfl]
      have hz : R k (fun j => if j = k then f j else 0) = R k (fun _ => 0) :=
        R_ext k fun j hj => by rw [ite_eq_right (by omega)]
      rw [hz, R_nil, Rat.zero_add]
    · rw [ite_eq_right h0, ih (by omega), Rat.add_zero]

private theorem group_pair (f : Nat → Nat → Rat) (p : Nat) (hp : p < 25) :
    R 13 (fun i => R 13 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0) := by
  rw [R_pad (show 13 ≤ 25 by decide), R_pad (show p+1 ≤ 25 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 12 ∧ i ≤ p ∧ p-i ≤ 12
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 13 (fun j => if p = i+j then f i j else 0) =
        R 13 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 13
    · have hx : R 13 (fun j => if p = i+j then f i j else 0) = R 13 (fun _ => 0) :=
        R_ext 13 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem convolution (f : Nat → Nat → Rat) :
    R 13 (fun i => R 13 (fun j => f i j)) =
    R 25 (fun p => R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)) := by
  calc
    _ = R 13 (fun i => R 13 fun j => R 25 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 25 by omega) (fun _ => f i j)).symm
    _ = R 13 (fun i => R 25 fun p => R 13 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group_pair f)

theorem signed_align (f : Int → Rat) :
    sum (signed 6) f = R 13 (fun i => f (offset i)) := by
  rw [show signed 6 = [6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide +kernel]
  simp only [sum, offset]
  grind

theorem unsigned_align (f : Nat → Rat) : sum (unsigned 6) f = R 7 f := by
  rw [show unsigned 6 = [6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
  simp only [sum]
  grind


def pair (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)

private theorem pair_swap (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair p fun i u => f i u j) := by
  unfold pair
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 12 ∧ p-i ≤ 12
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]

theorem box_groups (f : Kernel) :
    box 6 f = R 25 (fun p => R 25 (fun v =>
      pair p (fun i u => pair v (fun j w => R 7 fun b =>
        f (offset i) (offset j) (offset u) (offset w) b)))) := by
  let g := fun i j u w => R 7 fun b => f (offset i) (offset j) (offset u) (offset w) b
  have hx : box 6 f =
      R 13 (fun i => R 13 fun u => R 13 fun j => R 13 fun w => g i j u w) := by
    simp only [box, signed_align, unsigned_align, g]
    apply R_ext; intro i _
    rw [R_swap]
  rw [hx, convolution]
  apply R_ext; intro p _
  rw [← pair_swap]
  unfold pair
  apply R_ext; intro i _
  split
  · exact convolution _
  · rfl

open Dicyclic.Mixed

def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance

def unitCell (s d p v i j u w : Nat) (top : Bool) :=
  if admissible d i j u w then
    flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top)
  else 0

private theorem center_one {s i j u w b d : Nat} (hs : s ≤ 1)
    (ha : admissible d i j u w) (top : Bool) :
    (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b =
      flag s d i j * flag s d u w * cell s d (i+u) (j+w) b top := by
  let p := centered s d hs
  have hi : p.ok (offset i) (offset j) ∧ p.ok (offset u) (offset w) := by
    unfold Params.ok offset p centered
    dsimp
    unfold admissible at ha
    omega
  let h := b + (j+w-(12+s))
  let k := b + (12+s-(j+w))
  have hh : p.h (offset j) (offset w) b = h := by
    unfold Params.h offset p h centered; dsimp; omega
  have hk : p.k (offset j) (offset w) b = k := by
    unfold Params.k offset p k centered; dsimp; omega
  have hg (a z : Nat) : p.gap (offset a) (offset z) = d+z-a := by
    unfold Params.gap offset p centered; dsimp; omega
  have hr : p.rows (offset i) (offset j) (offset u) (offset w) b =
      h+2*d+12+s-(i+u) := by
    unfold Params.rows
    rw [hg,hg,hk]
    unfold h k
    unfold admissible at ha
    omega
  have hc : p.cols (offset j) (offset w) b = h+2*d := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset i) (offset j) (offset u) (offset w) b =
      factor k (h+2*d+12+s-(i+u)) (h+2*d) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int) := by simp only [Params.C, p, centered, Int.natCast_zero, Int.sub_zero]
  unfold Params.kernel Params.mass Params.bare flag cell
  rw [ite_eq_left hi, hh,hk,hg,hg,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem center_group {s p v i j u w d : Nat} (hs : s ≤ 1)
    (hp : i+u = p) (hv : j+w = v) (top : Bool) :
    (R 7 fun b => (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b) =
      unitCell s d p v i j u w top := by
  subst p v
  unfold unitCell
  split
  next h =>
    rw [← R_left]
    exact R_ext _ fun b _ => center_one hs h top
  next h =>
    have hx : ¬ ((centered s d hs).ok (offset i) (offset j) ∧
        (centered s d hs).ok (offset u) (offset w)) := by
      unfold Params.ok offset centered
      dsimp
      unfold admissible at h; omega
    cases top <;> simp only [Params.kernel, Params.mass, ite_eq_right hx, Rat.zero_mul,
      Bool.false_eq_true, ↓reduceIte, R_nil]


open Dicyclic.Mixed Dicyclic.Bounds

theorem cast_cell_sum {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    (Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Rat) =
      (Mixed.common d : Rat) * R 7 (fun b => cell s d p v b top) := by
  rw [R_cast, ← R_left]
  exact R_ext _ fun b hb => cell_clear d hs hv (by omega) top

private theorem scaled_block {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    ((Mixed.block s d p v * Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Nat) : Rat) =
    (scaleD d : Rat) * pair p (fun i u =>
      pair v (fun j w => R 7 fun b =>
        (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b)) := by
  rw [Rat.natCast_mul, cast_cell_sum hs hv, Mixed.block, R_cast]
  unfold pair
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro i hip
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (v+1)]
    apply R_ext; intro j hjv
    have hx := center_group (d := d) hs (show i+(p-i) = p by omega) (show j+(v-j) = v by omega) top
    by_cases hj : j ≤ 12 ∧ v-j ≤ 12
    · simp only [ite_eq_left hj, hx]
      unfold unitCell
      by_cases ha : admissible d i j (p-i) (v-j)
      · have hall : j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) :=
          ⟨hj.1,hj.2,ha⟩
        rw [ite_eq_left hall, ite_eq_left ha, Rat.natCast_mul, flag_clear hs hi.1 hj.1,
          flag_clear hs hi.2 hj.2, scaleD, Rat.natCast_mul, Rat.natCast_mul]
        grind
      · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
          fun h => ha h.2.2
        rw [ite_eq_right hall, ite_eq_right ha, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
    · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
        fun h => hj ⟨h.1,h.2.1⟩
      rw [ite_eq_right hall, ite_eq_right hj, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

/-- The checked integer sums use grouped coordinates. This identity
regroups the actual five-dimensional rational box for either numerator
or denominator, without any bound on d. -/
theorem series_clear {s : Nat} (hs : s ≤ 1) (d : Nat) (top : Bool) :
    (Mixed.series s d top : Rat) =
      (scaleD d : Rat) * (centered s d hs).partialSum top 6 := by
  rw [Mixed.series, R_cast, Params.partialSum, box_groups, ← R_left]
  apply R_ext; intro p _
  rw [R_cast, ← R_left]
  exact R_ext _ fun v hv => scaled_block hs (by omega) d p top

theorem error_clear (d : Nat) :
    (Mixed.errorD d : Rat) = (scaleD d : Rat) * Tails.tail 6 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) (Mixed.tail_scaled d)
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 49)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^7+81 : Nat) : Rat) * q 49 = Tails.tail 6 :=
    by decide +kernel
  rw [← h]
  grind


open Dicyclic.Mixed

private theorem clear_gap {a b c d x : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : 1000000 * ((x*c) * (x*b)) + 17 * ((x*b) * (x*d)) < 1000000 * ((x*a) * (x*d))) :
    c/d + 17/1000000 < a/b := by
  have xx : 0 ≤ x*x := by
    cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
    | inl hp => exact Rat.mul_nonneg hp hp
    | inr hp =>
      have hn : 0 ≤ -x := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have ht : c*b + (17/1000000)*(b*d) < a*d := by
    apply Rat.lt_of_mul_lt_mul_right _ xx
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  have := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
  grind

theorem finite_gap {d : Nat} (h : Mixed.gap d) :
    (odd d).upper 6 + 17/1000000 < (even d).lower 6 := by
  unfold Mixed.gap at h
  dsimp only at h
  have hc := Rat.natCast_lt_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,show (10:Nat)^6 = 1000000 by decide,
    Rat.natCast_ofNat,series_clear (s := 0) (by decide),series_clear (s := 1) (by decide),
    error_clear] at hc
  have h0 := (even d).denom_pos 6
  have h1 := (odd d).denom_pos 6
  have ht := tail_pos 6
  have hbb : 0 < (even d).partialSum false 6 + Tails.tail 6 := by grind
  unfold Params.lower Params.upper
  apply clear_gap (x := (Mixed.scaleD d : Rat)) hbb h1
  unfold even odd
  simp only [Rat.mul_add] at hc ⊢
  exact hc

/-- The sole input is exactly the existing kernel certificate
`Dicyclic.Mixed.verified`. The conclusion concerns the infinite positive
series for every even multiplicity, including d > 32. -/
theorem all_even (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) :=
  transfer d (finite_gap (verified (min d 32) (Nat.min_le_right _ _)))

end Dicyclic.Tails

end
section -- Variation

/-!
Uniform variation estimate for the positive series (§4). Integer offsets
follow Tails.Params. Common factors independent of all offsets cancel
from the normalized finite and limiting laws. The conditional event test
can be chosen separately for each subset of outcomes.
-/

namespace Dicyclic.Variation

set_option maxHeartbeats 600000
open Dicyclic.Tails

/-- Symmetric absolute error on rational quantities. -/
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e

theorem Close.symm {a b e : Rat} (h : Close a b e) : Close b a e := ⟨h.2,h.1⟩

theorem Close.enlarge {a b e t : Rat} (h : Close a b e) (ht : e ≤ t) :
    Close a b t := by unfold Close at *; grind

theorem Close.scale {a b e t : Rat} (h : Close a b e) (ht : 0 ≤ t) :
    Close (t*a) (t*b) (t*e) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h.1 ht
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 ht
  unfold Close; grind

theorem Close.trans {a b c e f : Rat} (h : Close a b e) (g : Close b c f) :
    Close a c (e+f) := by unfold Close at *; grind

theorem Close.product {a b c d e f u v : Rat}
    (h : Close a b e) (g : Close c d f)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : c ≤ u) (hv : b ≤ v) (he : 0 ≤ e) (hf : 0 ≤ f) :
    Close (a*c) (b*d) (u*e + v*f) := by
  have h1 := (h.scale hc).enlarge (Rat.mul_le_mul_of_nonneg_right hu he)
  have h2 := (g.scale hb).enlarge (Rat.mul_le_mul_of_nonneg_right hv hf)
  rw [Rat.mul_comm c a, Rat.mul_comm c b] at h1
  exact h1.trans h2

theorem P_down {i j : Nat} (h : i ≤ j) : P i ≤ P j + q i := by
  have h1 := (P_relative h).1
  have h2 := Rat.mul_le_mul_of_nonneg_right (P_unit i).2 (q_nn i)
  have h3 := Rat.mul_nonneg (P_unit i).1 (q_nn j)
  grind

theorem P_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (P i) (P j) z := by
  unfold Close
  cases Nat.le_total i j with
  | inl h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn i
    grind
  | inr h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn j
    grind

theorem recip_ge (a : Nat) : 1 ≤ recip a := by
  apply Rat.le_of_mul_le_mul_left _ (P_pos a)
  rw [Rat.mul_one, recip, Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))]
  exact (P_unit a).2

def ratio (i j : Nat) := P i * recip j
theorem ratio_nn (i j : Nat) : 0 ≤ ratio i j := Rat.mul_nonneg (P_unit i).1 (recip_nn j)
theorem ratio_le (i j : Nat) : ratio i j ≤ 4 := by
  have := prod_le (P_unit i).1 (recip_nn j) (P_unit i).2 (recip_bound j)
  rw [Rat.one_mul] at this
  exact this

theorem ratio_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (ratio i j) 1 (4*z) := by
  have hz := Rat.le_trans (q_nn i) hi
  have h := ((P_close hi hj).scale (recip_nn j)).enlarge
    (Rat.mul_le_mul_of_nonneg_right (recip_bound j) hz)
  rw [Rat.mul_comm _ (P i), recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos j))] at h
  exact h

/-- Exact cost of the four ratios after cancelling common products. -/
theorem joint_close {z : Rat} {a b c d e f g h : Nat}
    (ha : q a ≤ z) (hb : q b ≤ z) (hc : q c ≤ z) (hd : q d ≤ z)
    (he : q e ≤ z) (hf : q f ≤ z) (hg : q g ≤ z) (hh : q h ≤ z) :
    Close (ratio a b * (ratio c d * (ratio e f * ratio g h))) 1 (340*z) := by
  have hz := Rat.le_trans (q_nn a) ha
  have step {x y u v : Rat} (hx : Close x 1 u) (hy : Close y 1 v)
      (hn : 0 ≤ x) (hu : x ≤ 4) (he : 0 ≤ u) (hf : 0 ≤ v) :
      Close (x*y) 1 (u+4*v) := by
    have k := hy.product hx hn (by decide +kernel) hu (by decide +kernel : (1:Rat) ≤ 1) hf he
    rw [Rat.mul_comm y x, Rat.one_mul, Rat.one_mul, Rat.add_comm] at k
    exact k
  have h1 := step (ratio_close he hf) (ratio_close hg hh) (ratio_nn _ _) (ratio_le _ _)
    (by grind) (by grind)
  have h2 := step (ratio_close hc hd) h1 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  have h3 := step (ratio_close ha hb) h2 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  exact h3.enlarge (by grind)


/-- D controls all distances of large indices from n/2. -/
def D (i j u v : Int) (t : Nat) :=
  2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t

def z (n d : Nat) := q (n/2) / q d

theorem z_pos (n d : Nat) : 0 < z n d :=
  (Rat.lt_div_iff (q_pos d)).mpr (by rw [Rat.zero_mul]; exact q_pos _)

theorem z_bound {i d n : Nat} (h : n/2 ≤ i+d) : q i ≤ z n d := by
  apply Rat.le_of_mul_le_mul_right _ (q_pos d)
  rw [z, Rat.div_mul_cancel (Rat.ne_of_gt (q_pos d)), ← q_add]
  exact q_mono h

def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j

/-- Admissibility i ≤ d+j and u ≤ d+v is included in p.mass. -/
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  0 ≤ B p n i ∧ 0 ≤ B p n u ∧
  (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧
  C p n j ≤ r p n ∧ C p n v ≤ r p n

instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance

def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) :=
  (C p n j - m p - p.h j v t).toNat

def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  ratio n (B p n i).toNat *
    (ratio n (B p n u).toNat *
      (ratio (C p n j).toNat (residual p n j v t) *
        ratio (C p n v).toNat (residual p n v j t)))

theorem corr_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ correction p n i j u v t := by
  unfold correction
  repeat' first | apply ratio_nn | apply Rat.mul_nonneg

theorem corr_pos (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 < correction p n i j u v t := by
  unfold correction ratio
  repeat' first | apply Rat.mul_pos | apply P_pos | apply recip_pos

theorem nearby (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let err := z n (D i j u v t)
    q (B p n i).toNat ≤ err ∧ q (B p n u).toNat ≤ err ∧
    Close (correction p n i j u v t) 1 (340*err) := by
  have he := p.he
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · unfold correction
    apply joint_close
    all_goals apply z_bound
    all_goals simp only [residual, B, C, r, m, D, Params.h]
    all_goals omega -splitNatAbs

theorem outside {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : ¬valid p n i j u v t) : 1 ≤ z n (D i j u v t) := by
  rw [← q_zero]
  apply z_bound
  have he := p.he
  unfold valid B C r m Params.h at h
  unfold D
  omega -splitNatAbs

/-- All potentially nonzero tuples fit in the radius-r box. -/
theorem in_box {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold valid B C r m Params.h at h
  unfold Params.ok at h1 h2
  unfold r m
  omega


def G (i : Int) := q i.natAbs

theorem Gs (n : Nat) : sum (signed n) G + 2*q n = 3 := by
  induction n with
  | zero => rw [signed, sum, sum]; decide +kernel
  | succ n ih =>
    rw [signed, sum, sum]
    have h1 : G (n+1) = q (n+1) := by unfold G; congr
    have h2 : G (-(n+1)) = q (n+1) := by unfold G; congr
    rw [h1,h2,q_step]
    grind

theorem Gu (n : Nat) : sum (unsigned n) q + q n = 2 := by
  induction n with
  | zero => rw [unsigned, sum, sum]; decide +kernel
  | succ n ih => rw [unsigned, sum, q_step]; grind

def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))

theorem geom_nn (i j u v : Int) (t : Nat) : 0 ≤ geometric i j u v t := by
  unfold geometric G
  repeat' first | apply q_nn | apply Rat.mul_nonneg

theorem geom_sum (n : Nat) : box n geometric ≤ 162 := by
  have h := Gs n
  have h' := Gu n
  have hn := q_nn n
  have hp : sum (signed n) G ≤ 3 := by grind
  have hu : sum (unsigned n) q ≤ 2 := by grind
  have h1 : 0 ≤ sum (signed n) G := sum_nonneg _ fun _ _ => q_nn _
  have h2 : 0 ≤ sum (unsigned n) q := sum_nonneg _ fun _ _ => q_nn _
  simp only [box, geometric, sum_left, sum_right]
  have f {x y : Rat} (hx : 0 ≤ x) (he : x ≤ y) :
      0 ≤ sum (signed n) G * x ∧ sum (signed n) G * x ≤ 3*y :=
    ⟨Rat.mul_nonneg h1 hx, prod_le h1 hx hp he⟩
  have z1 := f h2 hu
  have z2 := f z1.1 z1.2
  have z3 := f z2.1 z2.2
  exact Rat.le_trans (f z3.1 z3.2).2 (by decide +kernel)

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem gaussian_geom {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (i : Int) :
    gauss a i ≤ 16 * (q (2*i.natAbs) * G i) := by
  have he : 2*i.natAbs + i.natAbs ≤ (i*(i+a)).toNat + 4 := by
    have h : 3*(i.natAbs : Int) ≤ i*(i+a)+4 := by
      by_cases h : 0 ≤ i
      · have := Int.mul_le_mul_of_nonneg_left ha h
        have := sq (i-2)
        rw [Int.natAbs_of_nonneg h]
        grind
      · have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ -i by omega)
        have := sq (i+2)
        rw [← Int.natAbs_neg i, Int.natAbs_of_nonneg (by omega)]
        grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 4 = 1/16 by decide +kernel] at h
  unfold gauss G
  grind

theorem square_geom (t : Nat) : square t ≤ 2*(q t * q t) := by
  have he : t+t ≤ t*t+1 := by
    have := sq (t-1)
    have h : (t:Int)+t ≤ t*t+1 := by grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 1 = 1/2 by decide +kernel] at h
  unfold square
  grind


/-- Summability with exponential slack, uniform over both lattice translates. -/
theorem tilted (p : Params) (i j u v : Int) (t : Nat) :
    p.mass i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by
  apply Rat.le_trans (p.mass_dom i j u v t)
  have h1 (x : Int) := gaussian_geom (a := p.A)
    (by unfold Params.A; have := p.hs; omega) (by unfold Params.A; omega) x
  have h2 (x : Int) := gaussian_geom (a := p.C)
    (by unfold Params.C; have := p.hs; have := p.he; omega) (by unfold Params.C; omega) x
  have h3 {x y a b : Rat} (hx : 0 ≤ x) (h : x ≤ a) (g : 0 ≤ y ∧ y ≤ b) :
      0 ≤ x*y ∧ x*y ≤ a*b := ⟨Rat.mul_nonneg hx g.1,prod_le hx g.1 h g.2⟩
  have hg (a k : Int) : 0 ≤ gauss a k := q_nn _
  have g1 := h3 (hg _ _) (h2 v) ⟨show 0 ≤ square t from q_nn _,square_geom t⟩
  have g2 := h3 (hg _ _) (h1 u) g1
  have g3 := h3 (hg _ _) (h2 j) g2
  have g4 := h3 (hg _ _) (h1 i) g3
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g4.2 (by decide +kernel : (0:Rat) ≤ 256))
  unfold D geometric
  rw [q_add, q_add, q_add, q_add, q_add, show q 2 = 1/4 by decide +kernel]
  grind

def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t =>
  if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0

/-- Conditional expectations or indicator probabilities at each coordinate. -/
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1

def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop :=
  ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v →
    Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)

def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t

def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162

theorem point_nn (n : Nat) : 0 ≤ pointBound n :=
  Rat.mul_nonneg (by decide +kernel) (q_nn _)

private theorem kernel_estimate {e c f g : Rat} (he : 0 ≤ e)
    (hc : Close c 1 (340*e)) (hg : 0 ≤ g ∧ g ≤ 1) (hgf : Close g f (2*e)) :
    Close (c*g) f (342*e) := by
  have h1 := hc.product hgf hg.1 (by decide +kernel) hg.2
    (by decide +kernel : (1:Rat) ≤ 1) (by grind) (by grind)
  rw [Rat.one_mul] at h1
  exact h1.enlarge (by grind)

theorem point_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (i j u v : Int) (t : Nat) :
    Close (weightTest (finiteWeight p n) g i j u v t)
      (weightTest p.mass f i j u v t) (pointBound n * geometric i j u v t) := by
  let e := z n (D i j u v t)
  have he := Rat.le_of_lt (z_pos n (D i j u v t))
  have hc : p.mass i j u v t * (342 * e) ≤ pointBound n * geometric i j u v t := by
    have hm := Rat.mul_le_mul_of_nonneg_right (tilted p i j u v t)
      (show 0 ≤ 342 * e from Rat.mul_nonneg (by decide +kernel) he)
    apply Rat.le_trans hm
    have hq : e * q (D i j u v t) = q (n/2) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _))
    unfold pointBound
    rw [← hq]
    grind
  apply Close.enlarge _ hc
  have hm := p.mass_nn i j u v t
  unfold weightTest finiteWeight
  split
  next hv =>
    by_cases hok : p.ok i j ∧ p.ok u v
    · have hh := nearby p n i j u v t
      have hq : q (B p n i).toNat + q (B p n u).toNat ≤ 2*e := by
        have h1 := hh.1
        have h2 := hh.2.1
        unfold e; grind
      have hu := (hgf i j u v t hv hok.1 hok.2).enlarge hq
      rw [Rat.mul_assoc]
      exact (kernel_estimate he hh.2.2 (hg i j u v t) hu).scale hm
    · simp only [Params.mass, ite_eq_right hok, Rat.zero_mul, Rat.add_zero, Close]
      exact ⟨Rat.le_refl,Rat.le_refl⟩
  next hv =>
    have ho : 1 ≤ e := outside hv
    have ht := hf i j u v t
    have hx : Close 0 (f i j u v t) (342 * e) := by unfold Close; grind
    have h := hx.scale hm
    rw [Rat.mul_zero] at h
    rw [Rat.zero_mul]
    exact h


theorem sum_add (xs : List α) (f g : α → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rw [sum, sum, sum, Rat.add_zero]
  | cons i xs ih => rw [sum,sum,sum,ih]; grind

theorem box_add (n : Nat) (f g : Kernel) :
    box n (fun i j u v t => f i j u v t + g i j u v t) = box n f + box n g := by
  simp only [box, sum_add]

theorem sum_close (L : Nat) {g f e : Kernel}
    (h : ∀ i j u v t, Close (g i j u v t) (f i j u v t) (e i j u v t)) :
    Close (box L g) (box L f) (box L e) := by
  constructor
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).1
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).2

theorem event_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (L : Nat) :
    Close (box L (weightTest (finiteWeight p n) g)) (box L (weightTest p.mass f)) (summed n) := by
  have h := sum_close L (e := fun i j u v t => pointBound n * geometric i j u v t)
    (point_estimate hg hf hgf)
  rw [box_left] at h
  exact h.enlarge (Rat.mul_le_mul_of_nonneg_left (geom_sum L) (point_nn n))

def one : Kernel := fun _ _ _ _ _ => 1

theorem one_test : Test one := fun _ _ _ _ _ => by unfold one; decide +kernel

theorem mass_estimate (p : Params) (n L : Nat) :
    Close (box L (finiteWeight p n)) (box L p.mass) (summed n) := by
  have hh : Coupled p n one one := by
    intro i j u v t _ _ _
    have h := q_nn (B p n i).toNat
    have h' := q_nn (B p n u).toNat
    unfold Close one
    grind
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest, one, Rat.mul_one]
  simpa only [eq] using event_estimate one_test one_test hh L

private theorem signed_mem (n : Nat) {i : Int} (hi : i ∈ signed n) :
    i.natAbs ≤ n := by
  induction n with
  | zero => simp only [signed,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [signed, List.mem_cons] at hi
    rcases hi with rfl | rfl | h
    · omega
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem unsigned_mem (n : Nat) {i : Nat} (hi : i ∈ unsigned n) :
    i ≤ n := by
  induction n with
  | zero => simp only [unsigned,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [unsigned, List.mem_cons] at hi
    rcases hi with rfl | h
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem sum_eq (xs : List α) {g f : α → Rat} (h : ∀ i ∈ xs, g i = f i) :
    sum xs g = sum xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum,sum,h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem signed_cut {R L : Nat} (h : R ≤ L) (f : Int → Rat) :
    sum (signed L) (fun i => if i.natAbs ≤ R then f i else 0) = sum (signed R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (signed_mem R hi)
  | @step L h ih =>
    have hL : R ≤ L := h
    rw [signed,sum,sum,ite_eq_right (by omega),ite_eq_right (by omega),ih,Rat.zero_add,Rat.zero_add]

theorem unsigned_cut {R L : Nat} (h : R ≤ L) (f : Nat → Rat) :
    sum (unsigned L) (fun i => if i ≤ R then f i else 0) = sum (unsigned R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (unsigned_mem R hi)
  | @step L h ih =>
    rw [unsigned,sum,ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le h)),ih,Rat.zero_add]

def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t =>
  if i.natAbs ≤ R then
    if j.natAbs ≤ R then
      if u.natAbs ≤ R then
        if v.natAbs ≤ R then
          if t ≤ R then f i j u v t else 0
        else 0
      else 0
    else 0
  else 0

theorem box_mask {R L : Nat} (h : R ≤ L) (f : Kernel) :
    box L (mask R f) = box R f := by
  have pull {α : Type} (xs : List α) (c : Prop) [Decidable c] (g : α → Rat) :
      sum xs (fun i => if c then g i else 0) = if c then sum xs g else 0 := by
    split
    next => rfl
    next =>
      induction xs with
      | nil => rfl
      | cons a xs ih => rw [sum,ih,Rat.add_zero]
  unfold box mask
  simp only [pull, unsigned_cut h, signed_cut h]


theorem support {p : Params} {n : Nat} (i j u v : Int) (t : Nat)
    (h : finiteWeight p n i j u v t ≠ 0) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold finiteWeight Params.mass at h
  split at h
  next hv =>
    split at h
    next hi => exact in_box hv hi.1 hi.2
    next => rw [Rat.zero_mul] at h; contradiction
  next => contradiction

theorem finite_box {p : Params} {n L : Nat} (h : r p n ≤ L) (f : Kernel) :
    box L (weightTest (finiteWeight p n) f) = box (r p n) (weightTest (finiteWeight p n) f) := by
  rw [← box_mask h]
  apply congrArg (box L)
  funext i j u v t
  by_cases hx : finiteWeight p n i j u v t = 0
  · simp only [mask,weightTest,hx,Rat.zero_mul,ite_self]
  · obtain ⟨h1,h2,h3,h4,h5⟩ := support i j u v t hx
    simp only [mask,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,ite_eq_left h4,ite_eq_left h5]

theorem finite_box_mass {p : Params} {n L : Nat} (h : r p n ≤ L) :
    box L (finiteWeight p n) = box (r p n) (finiteWeight p n) := by
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  simpa only [eq] using finite_box h one

theorem weight_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ finiteWeight p n i j u v t := by
  unfold finiteWeight
  split
  · exact Rat.mul_nonneg (p.mass_nn ..) (corr_nn ..)
  · exact Rat.le_refl

theorem zero_mass (p : Params) : 1 ≤ p.mass 0 0 0 0 0 := by
  have yes : p.ok 0 0 := by unfold Params.ok; omega
  have hh : p.h 0 0 0 = 0 := by unfold Params.h; omega
  have hx : p.mass 0 0 0 0 0 =
      (recip 0 * recip (p.k 0 0 0)) * (recip (p.gap 0 0) * recip (p.gap 0 0)) := by
    simp only [Params.mass, ite_eq_left (And.intro yes yes), Params.bare, gauss, hh,
      Int.zero_mul,Int.toNat_zero,Nat.zero_mul,q_zero,Rat.one_mul]
  have g {x y : Rat} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y := by
    have h := prod_le (by decide +kernel : (0:Rat) ≤ 1) (by decide +kernel) hx hy
    rw [Rat.one_mul] at h
    exact h
  rw [hx]
  exact g (g (recip_ge _) (recip_ge _)) (g (recip_ge _) (recip_ge _))

theorem mass_lower (p : Params) (L : Nat) : 1 ≤ box L p.mass := by
  have h := box_mono (f := p.mass) (Nat.zero_le L) p.mass_nn
  apply Rat.le_trans _ h
  simp only [box,signed,unsigned,sum,Rat.add_zero]
  exact zero_mass p

theorem finite_pos (p : Params) {n : Nat} (hn : 2 ≤ n) (L : Nat) :
    0 < box L (finiteWeight p n) := by
  have h := box_mono (f := finiteWeight p n) (Nat.zero_le L) (weight_nn p n)
  have hz : 0 < box 0 (finiteWeight p n) := by
    have hv : valid p n 0 0 0 0 0 := by
      have he := p.he
      unfold valid B C Params.h r m
      omega
    simp only [box,signed,unsigned,sum,Rat.add_zero,finiteWeight,ite_eq_left hv]
    exact Rat.mul_pos (by have := zero_mass p; grind) (corr_pos ..)
  grind

theorem test_box {w f : Kernel} (hw : ∀ i j u v t, 0 ≤ w i j u v t) (hf : Test f) (L : Nat) :
    0 ≤ box L (weightTest w f) ∧ box L (weightTest w f) ≤ box L w := by
  constructor
  · exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun t _ =>
        Rat.mul_nonneg (hw i j u v t) (hf i j u v t).1
  · apply box_cmp
    intro i _ j _ u _ v _ t _
    have h := Rat.mul_le_mul_of_nonneg_left (hf i j u v t).2 (hw i j u v t)
    rw [Rat.mul_one] at h
    exact h


def finiteMean (p : Params) (n : Nat) (g : Kernel) :=
  box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)

/-- Infinite normalized positive series, tested against a conditional event. -/
def limitCut (p : Params) (f : Kernel) (y : Rat) :=
  ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧
    y*b < box L (weightTest p.mass f)

/-- Absolute deviation at most e from x in terms of rational cuts. -/
def Within (cut : Rat → Prop) (x e : Rat) :=
  (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)

theorem full_event (p : Params) (y : Rat) : limitCut p one y ↔ y < 1 := by
  have eq : weightTest p.mass one = p.mass := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  unfold limitCut
  rw [eq]
  constructor
  · rintro ⟨L,b,hb,hu,hy⟩
    have h := hu L
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro hy
    obtain ⟨L,hL⟩ := tail_small (1-y) (by grind)
    have ht := hL L (Nat.le_refl _)
    have hm := mass_lower p L
    have hp := tail_pos L
    refine ⟨L,_,show 0 < box L p.mass + tail L by grind, p.all_boxes false L,?_⟩
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hy) (Rat.le_of_lt hp)
    have h2 := Rat.mul_le_mul_of_nonneg_right hm (show 0 ≤ 1-y by grind)
    grind

theorem event_mono {p : Params} {f : Kernel} (hf : Test f) {L R : Nat} (h : L ≤ R) :
    box L (weightTest p.mass f) ≤ box R (weightTest p.mass f) :=
  box_mono h fun i j u v t => Rat.mul_nonneg (p.mass_nn ..) (hf i j u v t).1

theorem finite_unit {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n) (hg : Test g) :
    0 ≤ finiteMean p n g ∧ finiteMean p n g ≤ 1 := by
  have hp := finite_pos p hn (r p n)
  have h := test_box (weight_nn p n) hg (r p n)
  unfold finiteMean
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

private theorem normalized {a b c d e : Rat} (hb : 0 < b) (ha : 0 ≤ a ∧ a ≤ b)
    (h : Close a c e) (g : Close b d e) : Close (a/b*d) c (2*e) := by
  have hx : 0 ≤ a/b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    exact ha.1
  have hy : a/b ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul]
    exact ha.2
  have he : 0 ≤ e := by unfold Close at h; grind
  have h1 := (g.symm.scale hx).enlarge (Rat.mul_le_mul_of_nonneg_right hy he)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul] at h1
  exact (h1.trans h).enlarge (by grind)

theorem large_box {p : Params} {n L : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (hL : r p n ≤ L) :
    Close (finiteMean p n g * box L p.mass) (box L (weightTest p.mass f)) (2*summed n) := by
  have ha := event_estimate hg hf hgf L
  have hb := mass_estimate p n L
  rw [finite_box hL] at ha
  rw [finite_box_mass hL] at hb
  exact normalized (finite_pos p hn _) (test_box (weight_nn p n) hg _) ha hb

/-- Uniform in the number of short factors and in the chosen event.
The conditional discrepancy is the surjectivity-conditioning error.
The constant, while deliberately generous, is entirely explicit. -/
theorem uniform_tv {p : Params} {n : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) :
    Within (limitCut p f) (finiteMean p n g) (2*summed n) := by
  have hx := finite_unit (p := p) hn hg
  have he : 0 ≤ 2*summed n := Rat.mul_nonneg (by decide +kernel)
    (Rat.mul_nonneg (point_nn n) (by decide +kernel))
  constructor
  · rintro y ⟨j,b,hb,hu,hy⟩
    let L := r p n + j
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).2
    have h2 := event_mono (p := p) hf (show j ≤ L by unfold L; omega)
    have h3 := Rat.mul_le_mul_of_nonneg_left (hu L) hx.1
    have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (mass_lower p L) (hu L)) he
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro y hy
    obtain ⟨j,hj⟩ := tail_small (finiteMean p n g - 2*summed n - y) (by grind)
    let L := r p n + j
    have ht := hj L (by unfold L; omega)
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).1
    have h2 := mass_lower p L
    have hp := tail_pos L
    have h3 := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind) (Rat.le_of_lt hp)
    have h4 := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ finiteMean p n g - y by grind)
    refine ⟨L, _, show 0 < box L p.mass + tail L by grind, p.all_boxes false L, ?_⟩
    grind

theorem geometric_rate (n : Nat) : 2*summed n = 14872398004224 * q (n/2) := by
  unfold summed pointBound; grind

theorem original (p : Params) : limitCut p p.F = p.meanCut := by rfl


/-- Extra finite factors in the two flag weights and intersection
distribution. Here a = c-m and a' = c'-m. -/
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b

def interFactor (n a a' h : Nat) :=
  P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n

theorem P_cancel (i : Nat) : P i * recip i = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos _))

theorem cancel (n b c a b' c' a' h : Nat) :
    P n * (flagFactor n b c a * flagFactor n b' c' a' * interFactor n a a' h) =
      ratio n b * (ratio n b' * (ratio c (a-h) * ratio c' (a'-h))) := by
  unfold ratio flagFactor interFactor
  have := P_cancel n
  have := P_cancel a
  have := P_cancel a'
  have := P_cancel (n-a)
  have := P_cancel (n-a')
  grind

def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat

theorem finite_formula (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let f := flagFactor n (B p n i).toNat (C p n j).toNat (a p n j)
    let g := flagFactor n (B p n u).toNat (C p n v).toNat (a p n v)
    let h := interFactor n (a p n j) (a p n v) (p.h j v t)
    finiteWeight p n i j u v t =
      if valid p n i j u v t then p.mass i j u v t * (P n * (f*g*h)) else 0 := by
  dsimp only
  have he : p.h v j t = p.h j v t := by unfold Params.h; omega
  have h1 : residual p n j v t = a p n j - p.h j v t := by unfold residual a; omega
  have h2 : residual p n v j t = a p n v - p.h j v t := by unfold residual a; rw [he]; omega
  unfold finiteWeight correction
  rw [h1,h2,cancel]

theorem offset_id {p : Params} {n : Nat} (hs : r p n % 2 = p.s)
    {i j u v : Int} {t : Nat} (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) :
    let a₁ := a p n j
    let a₂ := a p n v
    a₁ ≤ n ∧ a₂ ≤ n ∧ p.h j v t ≤ a₁ ∧ p.h j v t ≤ a₂ ∧
    p.k j v t + a₁ + a₂ = n + p.h j v t ∧
    (B p n i).toNat + p.gap i j = (C p n j).toNat ∧
    (B p n u).toNat + p.gap u v = (C p n v).toNat := by
  dsimp only
  unfold valid at hv
  unfold Params.ok at hi hu
  simp only [a,B,C,r,m,Params.gap,Params.h,Params.k] at *
  omega

theorem mean_error {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) :
    Within p.meanCut (finiteMean p n g) (14872398004224 * q (n/2)) := by
  rw [← geometric_rate]
  exact uniform_tv hn hg (fun _ _ _ _ _ => factor_unit _ _ _) hgf


/-- Unnormalized probability at |h-k|=d and t=min(h,k). -/
def piTerm (d t : Nat) :=
  q (t*(t+d)) * (recip t * recip (t+d))

def piSum (d L : Nat) := sum (unsigned L) (piTerm d)

theorem pi_zero (d : Nat) : piTerm d 0 = recip d := by
  unfold piTerm
  rw [Nat.zero_mul, Nat.zero_add, q_zero, show recip 0 = 1 by decide +kernel,
    Rat.one_mul,Rat.one_mul]

theorem pi_nn (d t : Nat) : 0 ≤ piTerm d t :=
  Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (recip_nn _) (recip_nn _))

theorem pi_le (d t : Nat) : piTerm d t ≤ 16*q (t*(t+d)) := by
  have hu := prod_le (recip_nn _) (recip_nn _) (recip_bound t) (recip_bound (t+d))
  have h := Rat.mul_le_mul_of_nonneg_left hu (q_nn (t*(t+d)))
  unfold piTerm
  grind

theorem inv_step (a : Nat) : recip (a+1) * (1-q (a+1)) = recip a := by
  have h := P_cancel (a+1)
  have := P_cancel a
  rw [P] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (P_pos a) <;> grind

theorem pi_shift (d t : Nat) :
    piTerm (d+1) t = piTerm d t * q t + piTerm d (t+1) * (1-q (t+1)) := by
  have h0 : t*(t+(d+1)) = t*(t+d)+t := by rw [← Nat.add_assoc, Nat.mul_succ]
  have h1 : (t+1)*(t+1+d) = t*(t+(d+1)) + (t+d+1) := by
    rw [Nat.succ_mul, show t+1+d = t+d+1 by omega, Nat.add_assoc]
  unfold piTerm
  rw [h1,h0,show t+1+d = t+d+1 by omega,show t+(d+1) = t+d+1 by omega,
    q_add _ (t+d+1),q_add _ t]
  have h := inv_step t
  have h' := inv_step (t+d)
  grind

theorem pi_step (d L : Nat) :
    piSum (d+1) L = piSum d L + piTerm d (L+1)*(1-q (L+1)) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero]
    rw [pi_shift,q_zero,Rat.mul_one]
  | succ L ih =>
    have h (a : Nat) : piSum a (L+1) = piTerm a (L+1) + piSum a L := by
      unfold piSum; rw [unsigned,sum]
    rw [h,h,ih,pi_shift d (L+1)]
    grind

theorem pi_distance (d L a : Nat) :
    piSum d L ≤ piSum (d+a) L ∧
    piSum (d+a) L ≤ piSum d L + (a:Rat) * (16*q ((L+1)*(L+1))) := by
  induction a with
  | zero => simp only [Nat.add_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ a ih =>
    have h : (L+1)*(L+1) ≤ (L+1)*(L+1+(d+a)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hu := q_mono h
    have hb := pi_le (d+a) (L+1)
    have hn := pi_nn (d+a) (L+1)
    have h1 := Rat.mul_nonneg hn (q_nn (L+1))
    have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (L+1)) hn
    rw [← Nat.add_assoc, pi_step, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem pi_range (d L : Nat) :
    recip d ≤ piSum d L ∧ piSum d L ≤ recip d + 16 * q d * (1 - q L) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero,pi_zero,q_zero]
    grind
  | succ L ih =>
    have h : d+(L+1) ≤ (L+1)*(L+1+d) := by rw [Nat.succ_mul]; omega
    have hu := q_mono h
    rw [q_add, q_step] at hu
    have hb := pi_le d (L+1)
    have hn := pi_nn d (L+1)
    have hh : piSum d (L+1) = piTerm d (L+1) + piSum d L := by
      unfold piSum; rw [unsigned,sum]
    rw [hh,q_step]
    grind


private theorem q_little (L : Nat) : (L : Rat) * q ((L+1)*(L+1)) ≤ q L := by
  have hp : L ≤ 2^L := by
    induction L with
    | zero => exact Nat.zero_le _
    | succ L ih =>
      have := Nat.two_pow_pos L
      rw [Nat.pow_succ]; omega
  have hs : L+L ≤ (L+1)*(L+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  have hq := q_mono hs
  rw [q_add] at hq
  apply Rat.le_trans (prod_le Rat.natCast_nonneg (q_nn _) (Rat.natCast_le_natCast.mpr hp) hq)
  rw [← Rat.mul_assoc, q_clear, Rat.one_mul]
  exact Rat.le_refl

theorem pi_close (d L : Nat) : Close (piSum d L) (recip L) (32*q L) := by
  have hh := pi_distance d L L
  have h1 := pi_range (d+L) L
  have h2 := recip_pair (show L ≤ d+L by omega)
  have h3 := Rat.mul_le_mul_of_nonneg_left (recip_bound (d+L)) (q_nn L)
  have h4 := q_little L
  have h5 := q_mono (show L ≤ d+L by omega)
  have h6 := Rat.mul_nonneg (q_nn (d+L)) (q_nn L)
  have h7 := q_nn L
  unfold Close
  grind

theorem pi_normalized (d L : Nat) : Close (P L * piSum d L) 1 (32*q L) := by
  have h := (pi_close d L).scale (P_unit L).1
  rw [P_cancel] at h
  have hx := Rat.mul_le_mul_of_nonneg_right (P_unit L).2
    (show 0 ≤ 32*q L by exact Rat.mul_nonneg (by decide +kernel) (q_nn _))
  rw [Rat.one_mul] at hx
  exact h.enlarge hx

theorem q_small (x : Rat) (hx : 0 < x) : ∃ L : Nat, ∀ n, L ≤ n → 32*q n < x := by
  let L := (32 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((32 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (32 / x)
  have h : 32 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    clear hn hn' h hu
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step,Rat.natCast_add,Rat.natCast_ofNat]
      grind
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

/-- The positive sum over h-k fixed is exactly 1/P∞, expressed by
equality of the lower cuts of the two increasing partial sequences. -/
theorem pi_mass (d : Nat) (x : Rat) :
    (∃ L, x < piSum d L) ↔ (∃ L, x < recip L) := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (piSum d j - x) (by grind)
    let L := j+n
    have hm : piSum d j ≤ piSum d L :=
      unsigned_mono (Nat.le_add_right _ _) (pi_nn d)
    have he := (pi_close d L).1
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (recip j - x) (by grind)
    let L := j+n
    have hm : recip j ≤ recip L := (recip_pair (Nat.le_add_right _ _)).1
    have he := (pi_close d L).2
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩

theorem pi_limit (d : Nat) (ε : Rat) (hε : 0 < ε) :
    ∃ N, ∀ L, N ≤ L → Close (P L * piSum d L) 1 ε := by
  obtain ⟨N,hN⟩ := q_small ε hε
  exact ⟨N,fun L hL => (pi_normalized d L).enlarge (Rat.le_of_lt (hN L hL))⟩

theorem pi_coordinate (p : Params) (j v : Int) (t : Nat) :
    piTerm (j+v-p.s-p.e).natAbs t =
      q (p.h j v t * p.k j v t) * (recip (p.h j v t) * recip (p.k j v t)) := by
  let d := j+v-p.s-p.e
  have hh : p.h j v t = t+d.natAbs ∧ p.k j v t = t ∨
      p.h j v t = t ∧ p.k j v t = t+d.natAbs := by
    unfold Params.h Params.k d
    omega
  change piTerm d.natAbs _ = _
  unfold piTerm
  rcases hh with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k,Nat.mul_comm t, Rat.mul_comm (recip t)]
  · rw [h,k]

end Dicyclic.Variation

end
section -- MatrixHit

/-!
Matrix probabilities used by the positive series. Vectors and matrices are
nested finite tuples of binary coordinates and columns. Their counting
functionals enumerate all choices recursively. The derived column recurrence
is identified with the integer algorithm and then with the normalized factor
in the summands.
-/

namespace Dicyclic.MatrixHit

set_option maxHeartbeats 600000
open Classical

/-- Binary column space, with the first coordinate exposed. -/
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n

def zero : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false, zero n)

def add : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, u, v => (u.1 ^^ v.1, add n u.2 v.2)

theorem add_zero (n : Nat) (v : V n) : add n v (zero n) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih => simp [zero, add, ih] <;> rfl

theorem add_self (n : Nat) (v : V n) : add n v v = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero, add, ih] <;> rfl

theorem add_comm (n : Nat) (u v : V n) : add n u v = add n v u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, add, ih]; cases u.1 <;> cases v.1 <;> rfl

theorem add_assoc (n : Nat) (u v w : V n) :
    add n (add n u v) w = add n u (add n v w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [add, ih]
    cases u.1 <;> cases v.1 <;> cases w.1 <;> rfl

theorem add_twice (n : Nat) (u v : V n) : add n (add n u v) v = u := by
  rw [add_assoc,add_self,add_zero]

theorem eq_iff (n : Nat) (u v : V n) : add n u v = zero n ↔ u = v := by
  constructor
  · intro h
    rw [← add_twice n u v, h, add_comm, add_zero]
  · intro h; subst v; exact add_self _ _

/-- All coordinate choices contribute once. -/
def vectors : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vectors n (fun v => f (false,v)) + vectors n (fun v => f (true,v))

theorem vectors_const (n c : Nat) : vectors n (fun _ => c) = 2^n * c := by
  induction n with
  | zero => simp [vectors]
  | succ n ih => rw [vectors, ih, Nat.pow_succ]; grind

theorem vectors_add (n : Nat) (f g : V n → Nat) :
    vectors n (fun v => f v + g v) = vectors n f + vectors n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors, ih]; omega

theorem vectors_scale (n a : Nat) (f : V n → Nat) :
    vectors n (fun v => a * f v) = a * vectors n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors, ih, Nat.mul_add]

private theorem add_congr {a b c d : Nat} (ha : a = b) (hc : c = d) :
    a+c = b+d := by rw [ha,hc]

theorem vectors_translation (n : Nat) (u : V n) (f : V n → Nat) :
    vectors n (fun v => f (add n v u)) = vectors n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vectors, vectors]
    obtain ⟨b,u⟩ := u
    cases b
    · exact add_congr (ih u (fun v => f (false,v))) (ih u (fun v => f (true,v)))
    · rw [Nat.add_comm]
      exact add_congr (ih u (fun v => f (false,v))) (ih u (fun v => f (true,v)))

theorem vectors_single (n : Nat) (u : V n) (a : Nat) :
    vectors n (fun v => if v = u then a else 0) = a := by
  induction n with
  | zero => cases u; rw [vectors, ite_eq_left (by rfl)]
  | succ n ih =>
    obtain ⟨b,u⟩ := u
    rw [vectors]
    have e (c d : Bool) (x y : V n) :
        ((c,x) : V (n+1)) = (d,y) ↔ c=d ∧ x=y := Prod.mk.injEq .. |>.to_iff
    cases b <;> simp [e,ih,vectors_const]


/-- A quotient by the line generated by a nonzero column. -/
structure Projection (n : Nat) (x : V (n+1)) where
  map : V (n+1) → V n
  linear : ∀ u v, map (add (n+1) u v) = add n (map u) (map v)
  ker : ∀ u, map u = zero n ↔ u = zero (n+1) ∨ u = x
  scale : ∀ f, vectors (n+1) (fun u => f (map u)) = 2 * vectors n f

def first (n : Nat) (x : V n) : Projection n (true,x) where
  map u := if u.1 then add n u.2 x else u.2
  linear := by
    rintro ⟨a,u⟩ ⟨b,v⟩
    cases a <;> cases b <;> simp only [add, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · rw [add_assoc]
    · rw [add_assoc, add_assoc, add_comm n x]
    · rw [add_assoc n u x, add_comm n x, add_twice]
  ker := by
    rintro ⟨b,v⟩
    rw [zero]
    cases b <;> simp [eq_iff]
  scale := by
    intro f
    rw [vectors]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [vectors_translation]
    exact (Nat.two_mul _).symm

def later (n : Nat) {x : V (n+1)} (p : Projection n x) : Projection (n+1) (false,x) where
  map u := (u.1,p.map u.2)
  linear := by
    intro u v
    change (u.1 ^^ v.1, p.map (add (n+1) u.2 v.2)) = (u.1 ^^ v.1, add n (p.map u.2) (p.map v.2))
    rw [p.linear]
  ker := by
    rintro ⟨b,v⟩
    change (b, p.map v) = (false, zero n) ↔ (b,v) = (false, zero (n+1)) ∨ (b,v) = (false,x)
    cases b <;> simp [p.ker]
  scale := by
    intro f
    rw [vectors, vectors.eq_2 n f]
    have h0 := p.scale (fun v => f (false,v))
    have h1 := p.scale (fun v => f (true,v))
    exact Eq.trans (congr (congrArg Nat.add h0) h1) (Nat.mul_add ..).symm

theorem projection (n : Nat) (x : V (n+1)) (hx : x ≠ zero (n+1)) :
    Nonempty (Projection n x) := by
  induction n with
  | zero =>
    obtain ⟨b,x⟩ := x
    cases x
    cases b
    · exact False.elim (hx rfl)
    · exact ⟨first _ _⟩
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    cases b
    · obtain ⟨p⟩ := ih x (by intro h; apply hx; rw [h]; rfl)
      exact ⟨later n p⟩
    · exact ⟨first _ _⟩

theorem project_eq {n : Nat} {x : V (n+1)} (p : Projection n x) (u v : V (n+1)) :
    p.map u = p.map v ↔ u = v ∨ add (n+1) u x = v := by
  rw [← eq_iff, ← p.linear, p.ker, eq_iff]
  have h : add (n+1) (add (n+1) u v) u = v := by
    rw [add_comm _ u v, add_twice]
  constructor
  · rintro (h0|h0)
    · exact Or.inl h0
    · right; rw [← h0, add_comm _ u, h]
  · rintro (h0|h0)
    · exact Or.inl h0
    · right; rw [← h0, ← add_assoc, add_self, add_comm, add_zero]


/-- A matrix is a tuple of columns. Multiplication chooses exactly the
columns with coefficient one and adds them over the binary field. -/
@[reducible] def Mat (r : Nat) : Nat → Type
  | 0 => Unit
  | c+1 => V r × Mat r c

def act (r : Nat) : (c : Nat) → Mat r c → V c → V r
  | 0, _, _ => zero r
  | c+1, m, z =>
    if z.1 then add r (act r c m.2 z.2) m.1 else act r c m.2 z.2

def spans (r c : Nat) (m : Mat r c) (y : V r) := ∃ z, act r c m z = y

theorem act_zero (r c : Nat) (m : Mat r c) : act r c m (zero c) = zero r := by
  induction c with
  | zero => rfl
  | succ c ih => rw [zero, act]; exact ih m.2

theorem spans_zero (r c : Nat) (m : Mat r c) : spans r c m (zero r) :=
  ⟨_,act_zero r c m⟩

theorem zero_column (r c : Nat) (m : Mat r c) (y : V r) :
    spans r (c+1) (zero r,m) y ↔ spans r c m y := by
  constructor
  · rintro ⟨⟨b,z⟩,h⟩
    refine ⟨z,?_⟩
    cases b <;> simpa [act,add_zero] using h
  · rintro ⟨z,h⟩
    exact ⟨(false,z),h⟩

theorem target_column (r c : Nat) (m : Mat r c) (y : V r) :
    spans r (c+1) (y,m) y := by
  refine ⟨(true,zero c),?_⟩
  change add r (act r c m (zero c)) y = y
  rw [act_zero, add_comm, add_zero]

def mapCols (r s : Nat) (f : V r → V s) : (c : Nat) → Mat r c → Mat s c
  | 0, _ => ()
  | c+1, m => (f m.1, mapCols r s f c m.2)

theorem act_map {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (m : Mat (n+1) c) (z : V c) :
    act n c (mapCols (n+1) n p.map c m) z = p.map (act (n+1) c m z) := by
  induction c with
  | zero => exact ((p.ker _).mpr (Or.inl rfl)).symm
  | succ c ih =>
    obtain ⟨b,z⟩ := z
    cases b
    · exact ih m.2 z
    · change add n (act n c (mapCols (n+1) n p.map c m.2) z) (p.map m.1) =
        p.map (add (n+1) (act (n+1) c m.2 z) m.1)
      rw [ih,p.linear]

theorem other_column {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (m : Mat (n+1) c) (y : V (n+1)) :
    spans (n+1) (c+1) (x,m) y ↔ spans n c (mapCols (n+1) n p.map c m) (p.map y) := by
  constructor
  · rintro ⟨⟨b,z⟩,h⟩
    refine ⟨z,?_⟩
    rw [act_map, project_eq]
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨z,h⟩
    rw [act_map, project_eq] at h
    cases h with
    | inl h => exact ⟨(false,z),h⟩
    | inr h => exact ⟨(true,z),h⟩

def matrices (r : Nat) : (c : Nat) → (Mat r c → Nat) → Nat
  | 0, f => f ()
  | c+1, f => vectors r (fun u => matrices r c (fun m => f (u,m)))

theorem matrices_const (r c a : Nat) : matrices r c (fun _ => a) = 2^(r*c)*a := by
  induction c with
  | zero => simp [matrices]
  | succ c ih =>
    rw [matrices]
    simp only [ih,vectors_const]
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^r),Nat.mul_assoc]

theorem matrices_proj {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (f : Mat n c → Nat) :
    matrices (n+1) c (fun m => f (mapCols (n+1) n p.map c m)) =
      2^c * matrices n c f := by
  induction c with
  | zero => simp [matrices,mapCols]
  | succ c ih =>
    rw [matrices, matrices.eq_2 n c f]
    have h (u : V (n+1)) :
        matrices (n+1) c (fun m => f (mapCols (n+1) n p.map (c+1) (u,m))) =
        2^c * matrices n c (fun m => f (p.map u,m)) := ih (fun m => f (p.map u,m))
    simp only [h, vectors_scale]
    rw [p.scale (fun u => matrices n c (fun m => f (u,m))), Nat.pow_succ, Nat.mul_assoc]


noncomputable def single (n : Nat) (x : V n) (a : Nat) (v : V n) := if v = x then a else 0

theorem single_count (n : Nat) (x : V n) (a : Nat) : vectors n (single n x a) = a :=
  vectors_single n x a

/-- Split the column sum using the two exceptional vectors. -/
theorem vectors_two (n : Nat) {x y : V (n+1)} (hne : x ≠ y)
    (f : V (n+1) → Nat) (a b c : Nat) (ha : f x = a) (hb : f y = b)
    (hc : ∀ z, z ≠ x → z ≠ y → f z = c) :
    vectors (n+1) f = a+b+(2^(n+1)-2)*c := by
  have h (z : V (n+1)) :
      f z + (single (n+1) x c z + single (n+1) y c z) =
      c + (single (n+1) x a z + single (n+1) y b z) := by
    unfold single
    by_cases h0 : z = x
    · subst z; simp [ha,hne,Nat.add_comm]
    by_cases h1 : z = y
    · subst z; simp [hb,h0,Nat.add_comm]
    · simp [hc z h0 h1,h0,h1]
  have hd := congrArg (vectors (n+1)) (funext h)
  simp only [vectors_add, vectors_const] at hd
  have h1 := single_count (n+1) x c
  have h2 := single_count (n+1) y c
  have h3 := single_count (n+1) x a
  have h4 := single_count (n+1) y b
  rw [h1,h2,h3,h4] at hd
  have hp : 2 ≤ 2^(n+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n+1 by omega)
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right c hp
  omega

noncomputable def hits (r c : Nat) (y : V r) :=
  matrices r c (fun m => if spans r c m y then 1 else 0)

theorem hits_zero (r c : Nat) : hits r c (zero r) = 2^(r*c) := by
  simp only [hits, spans_zero, ↓reduceIte, matrices_const, Nat.mul_one]

/-- Actual cardinality of the matrices whose image contains the fixed
nonzero target. Quotienting the other columns gives 2^c lifts. -/
theorem hits_count (r c : Nat) (y : V r) (hy : y ≠ zero r) :
    hits r c y = Bounds.hit r c := by
  induction c generalizing r with
  | zero =>
    have he : ¬spans r 0 () y := fun ⟨_,h⟩ => hy h.symm
    unfold hits
    rw [matrices,ite_eq_right he]
    cases r <;> rfl
  | succ c ih =>
    cases r with
    | zero => cases y; exact False.elim (hy rfl)
    | succ r =>
      let f (x : V (r+1)) := matrices (r+1) c (fun m =>
        if spans (r+1) (c+1) (x,m) y then 1 else 0)
      have ha : f (zero (r+1)) = Bounds.hit (r+1) c := by
        apply Eq.trans _ (ih (r+1) y hy)
        unfold f hits
        apply congrArg (matrices (r+1) c)
        funext m
        rw [zero_column]
      have hb : f y = 2^((r+1)*c) := by
        have H : f y = matrices (r+1) c (fun _ => 1) := by
          unfold f
          apply congrArg (matrices (r+1) c)
          funext m
          rw [ite_eq_left (target_column (r+1) c m y)]
        rw [H, matrices_const, Nat.mul_one]
      have hc (x : V (r+1)) (hx : x ≠ zero (r+1)) (hxy : x ≠ y) :
          f x = 2^c * Bounds.hit r c := by
        obtain ⟨p⟩ := projection r x hx
        have hne : p.map y ≠ zero r := fun h => (p.ker y |>.mp h).elim hy (Ne.symm hxy)
        have eq (m : Mat (r+1) c) :
            (if spans (r+1) (c+1) (x,m) y then 1 else 0) =
              if spans r c (mapCols (r+1) r p.map c m) (p.map y) then 1 else 0 := by
          simp only [other_column p]
        unfold f
        simp only [eq]
        rw [matrices_proj p c (fun m => if spans r c m (p.map y) then 1 else 0)]
        exact congrArg (fun z => 2^c * z) (ih r (p.map y) hne)
      change vectors (r+1) f = _
      rw [vectors_two r (Ne.symm hy) f _ _ _ ha hb hc, Bounds.hit, Nat.mul_assoc]

/-- Normalization by the cardinality of the full matrix space. -/
theorem probability_exact (r c : Nat) (y : V r) (hy : y ≠ zero r) :
    (hits r c y : Rat) / (matrices r c (fun _ => 1) : Rat) = Tails.probability r c := by
  rw [matrices_const, Nat.mul_one, hits_count r c y hy, ← Tails.hit_clear, Rat.div_def]
  have h : ((2^(r*c) : Nat) : Rat)⁻¹ = Tails.q (r*c) := by
    have hp : ((2^(r*c) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))
    have he := Rat.inv_mul_cancel _ hp
    have hq := Tails.q_clear (r*c)
    grind
  rw [h]


/-- Concatenate a vector of l constrained coordinates and a vector
of k target coordinates. Tuples expose the newest coordinate first. -/
def join (l : Nat) : (k : Nat) → V l → V k → V (l+k)
  | 0, w, _ => w
  | k+1, w, u => (u.1, join l k w u.2)

theorem join_zero (l k : Nat) : join l k (zero l) (zero k) = zero (l+k) := by
  induction k with
  | zero => rfl
  | succ k ih => change (false, join l k (zero l) (zero k)) = (false,zero (l+k)); rw [ih]

theorem join_add (l k : Nat) (w w' : V l) (u u' : V k) :
    add (l+k) (join l k w u) (join l k w' u') =
      join l k (add l w w') (add k u u') := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (u.1 ^^ u'.1,add (l+k) (join l k w u.2) (join l k w' u'.2)) =
      (u.1 ^^ u'.1,join l k (add l w w') (add k u.2 u'.2))
    rw [ih]

theorem join_inj (l k : Nat) (w w' : V l) (u u' : V k) :
    join l k w u = join l k w' u' ↔ w = w' ∧ u = u' := by
  induction k with
  | zero => cases u; cases u'; rw [join,join]; simp
  | succ k ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,u'⟩ := u'
    change (a,join l k w u) = (b,join l k w' u') ↔ w = w' ∧ (a,u) = (b,u')
    simp only [Prod.mk.injEq, ih]; grind

theorem vectors_join (l k : Nat) (f : V (l+k) → Nat) :
    vectors (l+k) f = vectors k (fun u => vectors l (fun w => f (join l k w u))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change vectors (l+k+1) f = _
    rw [vectors, vectors.eq_2 k]
    exact congr (congrArg Nat.add (ih (fun v => f (false,v)))) (ih (fun v => f (true,v)))

theorem vectors_swap (l k : Nat) (f : V l → V k → Nat) :
    vectors l (fun u => vectors k (fun v => f u v)) =
    vectors k (fun v => vectors l (fun u => f u v)) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [vectors.eq_2 l, vectors_add, ih]

theorem matrices_swap (r c k : Nat) (f : Mat r c → V k → Nat) :
    matrices r c (fun m => vectors k (fun v => f m v)) =
    vectors k (fun v => matrices r c (fun m => f m v)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [matrices]
    simp only [ih]
    rw [vectors_swap]
    rfl

def stack (l k : Nat) : (c : Nat) → Mat l c → Mat k c → Mat (l+k) c
  | 0, _, _ => ()
  | c+1, m, t => (join l k m.1 t.1, stack l k c m.2 t.2)

theorem matrices_stack (l k c : Nat) (f : Mat (l+k) c → Nat) :
    matrices (l+k) c f =
      matrices k c (fun t => matrices l c (fun m => f (stack l k c m t))) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [matrices, vectors_join, matrices.eq_2 k]
    apply congrArg (vectors k)
    funext u
    rw [← show (matrices k c fun t => vectors l fun w =>
        matrices l c (fun m => f (stack l k (c+1) (w,m) (u,t)))) =
        matrices k c (fun t => matrices l (c+1) (fun m => f (stack l k (c+1) m (u,t)))) by rfl,
      matrices_swap]
    apply congrArg (vectors l)
    funext w
    exact ih (fun z => f (join l k w u,z))

theorem act_stack (l k c : Nat) (m : Mat l c) (t : Mat k c) (z : V c) :
    act (l+k) c (stack l k c m t) z = join l k (act l c m z) (act k c t z) := by
  induction c with
  | zero => exact (join_zero l k).symm
  | succ c ih =>
    obtain ⟨b,z⟩ := z
    cases b
    · exact ih m.2 t.2 z
    · change add (l+k) (act (l+k) c (stack l k c m.2 t.2) z) (join l k m.1 t.1) =
        join l k (add l (act l c m.2 z) m.1) (add k (act k c t.2 z) t.1)
      rw [ih, join_add]

theorem stack_iff (l k c : Nat) (m : Mat l c) (t : Mat k c) (y : V k) :
    spans (l+k) c (stack l k c m t) (join l k (zero l) y) ↔
      ∃ z, act l c m z = zero l ∧ act k c t z = y := by
  simp only [spans, act_stack, join_inj]


/-- Count triples (y,T,M) with y in the image of T restricted to ker M. -/
noncomputable def restricted (k l c : Nat) :=
  vectors k (fun y => matrices k c (fun t => matrices l c (fun m =>
    if ∃ z, act l c m z = zero l ∧ act k c t z = y then 1 else 0)))

theorem restricted_count (k l c : Nat) :
    restricted k l c = 2^((l+k)*c) + (2^k-1) * Bounds.hit (l+k) c := by
  let f (y : V k) := hits (l+k) c (join l k (zero l) y)
  have hf : restricted k l c = vectors k f := by
    unfold restricted f hits
    apply congrArg (vectors k)
    funext y
    rw [matrices_stack]
    apply congrArg (matrices k c)
    funext t
    apply congrArg (matrices l c)
    funext m
    rw [stack_iff]
  rw [hf]
  let a := 2^((l+k)*c)
  let b := Bounds.hit (l+k) c
  have h (y : V k) : f y + single k (zero k) b y = b + single k (zero k) a y := by
    by_cases hy : y = zero k
    · rw [hy]
      simp only [f, join_zero, hits_zero, single, ↓reduceIte, a, Nat.add_comm]
    · have hv : join l k (zero l) y ≠ zero (l+k) := by
        rw [← join_zero, ne_eq, join_inj]
        exact fun h => hy h.2
      simp only [f, hits_count _ _ _ hv, single, ite_eq_right hy, b]
  have hd := congrArg (vectors k) (funext h)
  simp only [vectors_add, vectors_const, single_count] at hd
  have hh := Nat.mul_le_mul_right b (show 1 ≤ 2^k from Nat.two_pow_pos _)
  change vectors k f = a + (2^k-1)*b
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem sample_size (k l c : Nat) :
    vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) =
      2^k * 2^((l+k)*c) := by
  simp only [matrices_const,vectors_const,Nat.mul_one]
  rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2^(l*c))]

/-- Exact mean in §6, including k=0, l=0, c=0. The restriction is
formed on actual independent matrices M and T and a uniform target y. -/
theorem factor_exact (k l c : Nat) :
    (restricted k l c : Rat) /
        (vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) =
      Tails.factor k (k+l) c := by
  rw [restricted_count,sample_size,Nat.add_comm k l,Tails.factor, ← Tails.hit_clear]
  have he : ((2^k * 2^((l+k)*c) : Nat) : Rat)⁻¹ = Tails.q k * Tails.q ((l+k)*c) := by
    have hp : ((2^k * 2^((l+k)*c) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
    have hc := Rat.inv_mul_cancel _ hp
    rw [Rat.natCast_mul] at hc ⊢
    have := Tails.q_clear k
    have := Tails.q_clear ((l+k)*c)
    grind
  rw [Rat.div_def, he, Rat.natCast_add, Rat.natCast_mul,
    Tails.cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _), Rat.natCast_ofNat]
  have := Tails.q_clear k
  have := Tails.q_clear ((l+k)*c)
  grind


/-- The conditional probability is the same function used in every
five-dimensional summand of the tail and interval proofs. -/
theorem cell_exact (p : Tails.Params) (i j u v : Int) (b : Nat) :
    let k := p.k j v b
    let l := p.gap i j + p.gap u v
    let c := p.cols j v b
    (restricted k l c : Rat) /
        (vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) =
      p.F i j u v b := by
  dsimp only
  rw [factor_exact, Tails.Params.F, Tails.Params.rows, Nat.add_assoc]

end Dicyclic.MatrixHit

end
section -- Conditioning

/-! Surjectivity conditioning directly from the column distribution. -/
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
set_option maxHeartbeats 800000

def full (r c : Nat) (m : Mat r c) := ∀ y : V r, spans r c m y
def bad (r c : Nat) := matrices r c (fun m => if full r c m then 0 else 1)

theorem bad_zero (c : Nat) : bad 0 c = 0 := by
  have h (m : Mat 0 c) : full 0 c m := by
    intro y
    cases y
    exact spans_zero 0 c m
  simp [bad,h,matrices_const]

theorem proj_onto {n : Nat} {x : V (n+1)} (p : Projection n x) (y : V n) :
    ∃ u, p.map u = y := by
  apply Classical.byContradiction
  intro h
  have e (u : V (n+1)) : single n y 1 (p.map u) = 0 :=
    ite_eq_right (fun a => h ⟨u,a⟩)
  have he := p.scale (single n y 1)
  simp only [e,vectors_const,single_count] at he
  omega

theorem full_column {n : Nat} {x : V (n+1)} (p : Projection n x) (c : Nat)
    (m : Mat (n+1) c) :
    full (n+1) (c+1) (x,m) ↔ full n c (mapCols (n+1) n p.map c m) := by
  constructor
  · intro h y
    obtain ⟨u,rfl⟩ := proj_onto p y
    exact (other_column p c m u).mp (h u)
  · intro h y
    exact (other_column p c m y).mpr (h _)

theorem vectors_one (n : Nat) (x : V n) (f : V n → Nat) (k : Nat)
    (h : ∀ y, y ≠ x → f y = k) :
    vectors n f = f x + (2^n-1)*k := by
  have e : (fun y => f y + single n x k y) = fun y => single n x (f x) y + k := by
    funext y
    by_cases a : y = x
    · subst y; simp [single]
    · simp [single,a,h y a]
  have a := congrArg (vectors n) e
  simp only [vectors_add,single_count,vectors_const] at a
  have h1 := Nat.pow_pos (n := n) (by decide : 0 < 2)
  have h2 := Nat.mul_le_mul_right k (show 1 ≤ 2^n by omega)
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem bad_step (r c : Nat) :
    bad (r+1) (c+1) = bad (r+1) c + (2^(r+1)-1) * (2^c*bad r c) := by
  let f (x : V (r+1)) :=
    matrices (r+1) c (fun m => if full (r+1) (c+1) (x,m) then 0 else 1)
  have e : f (zero (r+1)) = bad (r+1) c := by
    unfold f bad
    apply congrArg (matrices (r+1) c)
    funext m
    rw [show full (r+1) (c+1) (zero (r+1),m) ↔ full (r+1) c m from forall_congr' (zero_column (r+1) c m)]
  change vectors (r+1) f = _
  rw [← e]
  apply vectors_one
  intro x hx
  obtain ⟨p⟩ := projection r x hx
  unfold f
  simp only [full_column p]
  exact matrices_proj p c (fun m => if full r c m then 0 else 1)

/-- The usual union bound, derived by a column recurrence. -/
theorem deficient_bound (r c : Nat) :
    2^c * bad r c ≤ (2^r-1)*2^(r*c) := by
  induction c generalizing r with
  | zero =>
    cases r with
    | zero => simp [bad_zero]
    | succ r =>
      have e : 1 < 2^(r+1) := by
        have := Nat.pow_pos (n := r) (by decide : 0 < 2)
        rw [Nat.pow_succ]
        omega
      simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one,bad,matrices]
      split <;> omega
  | succ c ih =>
    cases r with
    | zero => simp [bad_zero]
    | succ r =>
      rw [bad_step,Nat.pow_succ,Nat.mul_add]
      let v := 2^(r+1)-1
      have a : 2^c*2*bad (r+1) c ≤ 2*(v * 2^((r+1)*c)) := by
        rw [Nat.mul_comm _ 2,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ih _)
      have b : 2^c*2*(v*(2^c*bad r c)) ≤ (2^c*2*v)*((2^r-1)*2^(r*c)) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ih _)
      refine Nat.le_trans (Nat.add_le_add a b) ?_
      change _ ≤ v * 2^((r+1)*(c+1))
      rw [Nat.mul_succ (r+1) c,Nat.pow_add 2 ((r+1)*c) (r+1),Nat.add_mul r 1 c,Nat.one_mul,Nat.pow_add 2 (r*c) c,
        Nat.pow_succ 2 r]
      have h : 2^r-1+1=2^r := Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2))
      calc
        _ = v * (2^(r*c)*2^c) * ((2^r-1+1)*2) := by grind
        _ ≤ _ := by rw [h,Nat.mul_assoc];exact Nat.le_refl _

open Dicyclic.Tails Dicyclic.Variation
theorem v_mono (r : Nat) {f g : V r → Nat} (h : ∀ x, f x ≤ g x) :
    vectors r f ≤ vectors r g := by
  induction r with
  | zero => exact h _
  | succ r ih => exact Nat.add_le_add (ih fun x => h (false,x)) (ih fun x => h (true,x))

theorem m_mono (r c : Nat) {f g : Mat r c → Nat} (h : ∀ x, f x ≤ g x) :
    matrices r c f ≤ matrices r c g := by
  induction c with
  | zero => exact h _
  | succ c ih => exact v_mono r (fun y => ih fun m => h (y,m))

theorem m_add (r c : Nat) (f g : Mat r c → Nat) :
    matrices r c (fun m => f m + g m) = matrices r c f + matrices r c g := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [matrices,matrices,matrices,← vectors_add]
    exact congrArg (vectors r) (funext fun x => ih (fun m => f (x,m)) (fun m => g (x,m)))

theorem bad_prob (r c : Nat) (rc : r ≤ c) :
    ((bad r c : Nat) : Rat) / ((2^(r*c) : Nat) : Rat) ≤ q (c-r) := by
  have e := deficient_bound r c
  have e' : 2^(c-r) * bad r c ≤ 2^(r*c) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le rc]
    exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := Rat.natCast_le_natCast.mpr e'
  rw [Rat.natCast_mul] at h
  have hpos := Rat.natCast_pos.mpr (Nat.two_pow_pos (r*c))
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hpos)]
  have m := Rat.mul_le_mul_of_nonneg_left h (q_nn (c-r))
  rw [← Rat.mul_assoc,Rat.mul_comm (q (c-r)),q_clear,Rat.one_mul] at m
  exact m

theorem full_positive (r c : Nat) (rc : r ≤ c) : bad r c < 2^(r*c) := by
  have e := deficient_bound r c
  have p : 2^r-1 < 2^c := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) rc
    have := Nat.two_pow_pos r
    omega
  have l := Nat.lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_right p (Nat.two_pow_pos _))
  exact Nat.lt_of_mul_lt_mul_left l

theorem ratios {x y u v : Rat} (hu : 0 < u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (xu : x ≤ u) (hy : 0 ≤ y) (yv : y ≤ v) :
    Close (x/u) ((x+y)/(u+v)) (v/(u+v)) := by
  have h : 0 < u+v := by grind
  have a : 0 ≤ x/u := by
    apply Rat.le_of_mul_le_mul_right _ hu
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hu),Rat.zero_mul]
    exact hx
  have b : x/u ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hu
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hu),Rat.one_mul]
    exact xu
  have e := Rat.mul_le_mul_of_nonneg_right b hv
  have f := Rat.mul_nonneg a hv
  constructor <;> apply Rat.le_of_mul_le_mul_right _ h <;>
    rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt h),Rat.div_mul_cancel (Rat.ne_of_gt h),
      Rat.mul_add,Rat.div_mul_cancel (Rat.ne_of_gt hu)] <;> grind

def prob (r c : Nat) (E : Mat r c → Prop) : Rat :=
  (matrices r c (fun m => if E m then 1 else 0) : Rat) / ((2^(r*c) : Nat) : Rat)

def givenFull (r c : Nat) (E : Mat r c → Prop) : Rat :=
  (matrices r c (fun m => if E m ∧ full r c m then 1 else 0) : Rat) /
  (matrices r c (fun m => if full r c m then 1 else 0) : Rat)

theorem condition_event (r c : Nat) (rc : r ≤ c) (E : Mat r c → Prop) :
    Close (givenFull r c E) (prob r c E) (q (c-r)) := by
  let u := matrices r c (fun m => if full r c m then 1 else 0)
  let x := matrices r c (fun m => if E m ∧ full r c m then 1 else 0)
  let y := matrices r c (fun m => if E m ∧ ¬ full r c m then 1 else 0)
  have a : u + bad r c = 2^(r*c) := by
    unfold u bad
    rw [← m_add]
    have eq : (fun m => (if full r c m then 1 else 0) + (if full r c m then 0 else 1)) =
        fun _ => (1 : Nat) := by funext m;split <;> rfl
    rw [eq,matrices_const,Nat.mul_one]
  have b : x+y = matrices r c (fun m => if E m then 1 else 0) := by
    unfold x y
    rw [← m_add]
    apply congrArg (matrices r c)
    funext m
    by_cases he : E m <;> by_cases h : full r c m <;> simp [he,h]
  have h1 : x ≤ u := m_mono r c (by intro m;split <;> split <;> grind)
  have h2 : y ≤ bad r c := m_mono r c (by intro m;split <;> split <;> grind)
  have h3 : 0 < u := by have := full_positive _ _ rc;omega
  have he := ratios (Rat.natCast_pos.mpr h3) (v := (bad r c : Rat)) Rat.natCast_nonneg
    (x := (x : Rat)) Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr h1)
    (y := (y : Rat)) Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr h2)
  rw [← Rat.natCast_add,← Rat.natCast_add,a,b] at he
  exact he.enlarge (bad_prob r c rc)

end
end Dicyclic.MatrixHit

end
section -- MatrixNull

/-! Restricting the defining matrices of two lower spaces to the common
forced subspace. Its coordinates occupy the last m columns. -/
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
set_option maxHeartbeats 600000

def pad (m : Nat) : (n : Nat) → V m → V (m+n)
  | 0, x => x
  | n+1, x => (false, pad m n x)

def restrictCols (r m : Nat) : (n : Nat) → Mat r (m+n) → Mat r m
  | 0, M => M
  | n+1, M => restrictCols r m n M.2

theorem act_pad (r m n : Nat) (M : Mat r (m+n)) (x : V m) :
    act r (m+n) M (pad m n x) = act r m (restrictCols r m n M) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih M.2

theorem matrices_restrict (r m n : Nat) (f : Mat r m → Nat) :
    matrices r (m+n) (fun M => f (restrictCols r m n M)) = 2^(r*n) * matrices r m f := by
  induction n with
  | zero => simp [restrictCols]
  | succ n ih =>
    change vectors r (fun _ => matrices r (m+n) (fun M => f (restrictCols r m n M))) = _
    simp only [ih,vectors_const]
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^r),Nat.mul_assoc]

theorem m_scale (r c t : Nat) (f : Mat r c → Nat) :
    matrices r c (fun M => t * f M) = t * matrices r c f := by
  induction c with
  | zero => rfl
  | succ n ih =>
    rw [matrices,matrices]
    simp only [ih,vectors_scale]

/-- Each stacked matrix has exactly the same number of ambient pairs. -/
theorem matrices_restrict_stack (l k m a b : Nat) (f : Mat (l+k) m → Nat) :
    matrices k (m+b) (fun N => matrices l (m+a) (fun M =>
      f (stack l k m (restrictCols l m a M) (restrictCols k m b N)))) =
      2^(l*a+k*b) * matrices (l+k) m f := by
  have e (N : Mat k (m+b)) := matrices_restrict l m a (fun M => f (stack l k m M (restrictCols k m b N)))
  simp only [e,m_scale]
  rw [matrices_restrict k m b (fun N => matrices l m (fun M => f (stack l k m M N)))]
  rw [Nat.pow_add,Nat.mul_assoc,matrices_stack]

def commonSize (l k m a b : Nat) (M : Mat l (m+a)) (N : Mat k (m+b)) : Nat :=
  vectors m (fun x =>
    if act l (m+a) M (pad m a x) = zero l ∧ act k (m+b) N (pad m b x) = zero k
    then 1 else 0)

def kerSize (r c : Nat) (M : Mat r c) : Nat :=
  vectors c (fun x => if act r c M x = zero r then 1 else 0)

theorem common_ker (l k m a b : Nat) (M : Mat l (m+a)) (N : Mat k (m+b)) :
    commonSize l k m a b M N =
      kerSize (l+k) m (stack l k m (restrictCols l m a M) (restrictCols k m b N)) := by
  simp only [commonSize,kerSize,act_pad,act_stack,← join_zero l k,join_inj]
end
end Dicyclic.MatrixHit

end
section -- FlagCount

/-! Count the possible lifts H without identifying quotient representatives. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}

theorem translate_sz (d : Domain A) (H : A → Prop) (a : A) :
    sz d (fun y => H (y-a)) = sz d H := by
  change d.sum (fun x => ind H (x-a)) = d.sum (ind H)
  simp only [AddCommGroup.sub_eq_add_neg]
  exact d.translate (ind H) (-a)

theorem fiber_size (d : Domain A) (h : Base H) (hx : dbl H x) :
    sz d (fun y => H y ∧ y+y=x) = sz d (soc H) := by
  rw [show (fun y => H y ∧ y+y=x) = fun y => soc H (y-liftOf H x) from
    funext fun _ => propext (fiber h hx),translate_sz]

theorem subgroup_size (d : Domain A) (h : Base H) :
    sz d H = sz d (soc H) * sz d (dbl H) := by
  exact uniform_fibers d d (fun y => y+y) H (dbl H) _
    (fun y hy => ⟨y,hy,rfl⟩) (fun _ hx => fiber_size d h hx)

def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)

theorem adjoin_base (s : Base S) (h : S (z+z)) : Base (adjoin S z) where
  zero := .inl s.zero
  plus := by
    rintro x y (hx|hx) (hy|hy)
    · exact .inl (s.plus hx hy)
    · exact .inr (by rw [show x+y-z=x+(y-z) by grind]; exact s.plus hx hy)
    · exact .inr (by rw [show x+y-z=x-z+y by grind]; exact s.plus hx hy)
    · exact .inl (by rw [show x+y=x-z+(y-z)+(z+z) by grind]; exact s.plus (s.plus hx hy) h)
  neg := by
    rintro x (hx|hx)
    · exact .inl (s.neg hx)
    · exact .inr (by rw [show -x-z= -(x-z)-(z+z) by grind]; exact s.minus (s.neg hx) h)

theorem outside (s : Base S) (hz : ¬ S z) (x : A) (hx : S x) : ¬ S (x-z) := by
  intro e
  have aux := s.minus hx e
  rw [show x-(x-z)=z by grind] at aux
  exact hz aux

theorem adjoin_size (d : Domain A) (s : Base S) (hz : ¬ S z) :
    sz d (adjoin S z) = 2 * sz d S := by
  unfold adjoin
  rw [sz_union (outside s hz),translate_sz,Nat.two_mul]

def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)

theorem cut_flag (s : Base S) (h : realization (adjoin S z) V H) :
    realization S V (cut S H) := by
  refine ⟨⟨⟨h.1.zero,by rw [show (0:A)+0=0 by grind];exact s.zero⟩,?_,?_⟩,?_,?_⟩
  · rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨h.1.plus hx hy,by rw [show x+y+(x+y)=x+x+(y+y) by grind]; exact s.plus sx sy⟩
  · rintro x ⟨hx,sx⟩
    exact ⟨h.1.neg hx,by rw [show -x + -x= -(x+x) by grind];exact s.neg sx⟩
  · funext y
    apply propext
    constructor
    · rintro ⟨x,⟨_,hs⟩,rfl⟩; exact hs
    · intro hy
      have aux : dbl H y := by rw [h.2.1]; exact .inl hy
      obtain ⟨x,hx,rfl⟩ := aux
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rw [← h.2.2]
    funext x
    apply propext
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨a,by rw [b]; exact s.zero⟩,b⟩⟩

theorem adjoin_flag (s : Base S) (hz : ¬ S z) (vz : V z) (e : x+x=z)
    (h : realization S V H) :
    realization (adjoin S z) V (adjoin H x) ∧ cut S (adjoin H x) = H := by
  have vx := vz
  rw [← h.2.2] at vx
  have hb := adjoin_base h.1 (show H (x+x) by rw [e]; exact vx.1)
  have hc : cut S (adjoin H x) = H := by
    funext a
    apply propext
    constructor
    · rintro ⟨ha,hs⟩
      rcases ha with h1|h2
      · exact h1
      · have h3 : S (a+a-z) := by
          rw [← h.2.1]
          exact ⟨_,h2,by grind⟩
        exact False.elim (outside s hz _ hs h3)
    · intro ha
      exact ⟨.inl ha,by rw [← h.2.1]; exact ⟨_,ha,rfl⟩⟩
  refine ⟨⟨hb,?_,?_⟩,hc⟩
  · funext a
    apply propext
    constructor
    · rintro ⟨y,(hy|hy),rfl⟩
      · exact .inl (by rw [← h.2.1];exact ⟨y,hy,rfl⟩)
      · exact .inr (by rw [← h.2.1];exact ⟨_,hy,by grind⟩)
    · rintro (ha|ha)
      · rw [← h.2.1] at ha
        obtain ⟨y,hy,rfl⟩ := ha
        exact ⟨_,.inl hy,rfl⟩
      · rw [← h.2.1] at ha
        obtain ⟨y,hy,ey⟩ := ha
        exact ⟨y+x,.inr (by rwa [show y+x-x=y by grind]),by grind⟩
  · rw [← h.2.2]
    funext a
    apply propext
    constructor
    · rintro ⟨ha,wa⟩
      have aux : cut S (adjoin H x) a := ⟨ha,by rw [wa];exact s.zero⟩
      rw [hc] at aux
      exact ⟨aux,wa⟩
    · exact fun ha => ⟨.inl ha.1,ha.2⟩

theorem recover (_s : Base S) (e : x+x=z) (h : realization (adjoin S z) V H)
    (hx : H x) : adjoin (cut S H) x = H := by
  funext y
  apply propext
  constructor
  · rintro (hy|hy)
    · exact hy.1
    · have aux := h.1.plus hy.1 hx
      rwa [show y-x+x=y by grind] at aux
  · intro hy
    have aux : adjoin S z (y+y) := by rw [← h.2.1];exact ⟨_,hy,rfl⟩
    rcases aux with a|b
    · exact .inl ⟨hy,a⟩
    · exact .inr ⟨h.1.minus hy hx,by rwa [show y-x+(y-x)=y+y-z by grind]⟩

def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)

/-- Count a subgroup and a chosen lift of z in two orders. -/
theorem lift_step (d : Domain A) (s : Base S) (hz : ¬ S z) (vz : V z)
    (ez : ∃ x, x+x=z) :
    lifts d (adjoin S z) V * sz d V = lifts d S V * sz d W := by
  let F (H : A → Prop) (x : A) := realization (adjoin S z) V H ∧ H x ∧ x+x=z
  let R (H : A → Prop) (x : A) := realization S V H ∧ x+x=z
  have eq : (predicates d).sum (fun H => sz d (F H)) =
      (predicates d).sum (fun H => sz d (R H)) := by
    unfold sz
    rw [Domain.swap,Domain.swap (predicates d)]
    apply d.congr
    intro x
    refine match_sel _ _ (p := fun H => F H x) (q := fun H => R H x)
      (fun H K => F H x ∧ cut S H = K) ?_ ?_ ?_
    · rintro H _ ⟨⟨h,hx,e⟩,rfl⟩
      exact ⟨⟨h,hx,e⟩,cut_flag s h,e⟩
    · intro H h
      exact ⟨_,fun _ => and_iff_right h⟩
    · rintro K ⟨h,e⟩
      obtain ⟨a,b⟩ := adjoin_flag s hz vz e h
      refine ⟨adjoin K x,?_⟩
      intro H
      constructor
      · rintro ⟨⟨hh,hx,_⟩,rfl⟩
        exact recover s e hh hx
      · rintro rfl
        exact ⟨⟨a,.inr (by rw [show x-x=0 by grind];exact h.1.zero),e⟩,b⟩
  unfold lifts sz
  rw [← Domain.mulRight,← Domain.mulRight]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Domain.congr
    intro H
    by_cases h : realization (adjoin S z) V H
    · have dz : dbl H z := by rw [h.2.1];exact .inr (by rw [show z-z=0 by grind];exact s.zero)
      simpa [F,ind,h,h.2.2,sz] using (fiber_size d h.1 dz).symm
    · simp [ind,F,h,sz]
      rw [show ind (fun _ : A => False) = fun _ => 0 by funext x;simp [ind]]
      simp [Domain.const]
  · apply Domain.congr
    intro H
    by_cases h : realization S V H
    · have full : Base (fun _ : A => True) := ⟨trivial,by intros; trivial,by intros; trivial⟩
      obtain ⟨y,ey⟩ := ez
      have hw : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
      simpa [R,h,ind,hw,sz] using fiber_size d full (show dbl (fun _ => True) z from ⟨y,trivial,ey⟩)
    · simp [ind,R,h,sz]
      rw [show ind (fun _ : A => False) = fun _ => 0 by funext x;simp [ind]]
      simp [Domain.const]

theorem lift_zero (d : Domain A) (v : Base V) (wv : ∀ x, V x → W x) :
    lifts d (fun x => x=0) V = 1 := by
  have he : soc V = V := funext fun x => propext
    ⟨fun h => h.1,fun h => ⟨h,wv x h⟩⟩
  apply sz_unique V
  · refine ⟨v,?_,he⟩
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact wv y hy
    · rintro rfl
      exact ⟨0,v.zero,wv _ v.zero⟩
  · intro H h
    rw [← h.2.2]
    funext x
    apply propext
    refine ⟨fun hx => ⟨hx,?_⟩,fun hx => hx.1⟩
    have aux : dbl H (x+x) := ⟨x,hx,rfl⟩
    rwa [h.2.1] at aux

/-- A basis-free count. The simultaneous induction computes dim U. -/
theorem lift_power (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, W z → ∃ x, x+x=z) :
    ∃ b : Nat, sz d U = 2^b ∧ lifts d U V * (sz d V)^b = (sz d W)^b := by
  have aux (xs : List A) :
      ∃ S : A → Prop, Base S ∧ (∀ x, S x → U x) ∧ (∀ x, x ∈ xs → U x → S x) ∧
        ∃ b : Nat, sz d S = 2^b ∧ lifts d S V * (sz d V)^b = (sz d W)^b := by
    induction xs with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl;exact u.zero,
        by simp,0,?_,?_⟩
      · exact sz_one _ _
      · simp [lift_zero d v wv]
    | cons z xs ih =>
      obtain ⟨S,s,su,all,b,szs,ct⟩ := ih
      by_cases h : U z ∧ ¬ S z
      · have vz := uv _ h.1
        have wz := wv _ vz
        refine ⟨adjoin S z,adjoin_base s (by rw [wz];exact s.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact su _ hx
          · have he := u.plus (su _ hx) h.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact s.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d s h.2,szs,Nat.pow_succ,Nat.mul_comm]
        · rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((sz d V)^b),
            ← Nat.mul_assoc,lift_step d s h.2 vz (onto _ wz),
            Nat.mul_right_comm,ct]
      · refine ⟨S,s,su,?_,b,szs,ct⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => h ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨S,_,su,all,e⟩ := aux d.items
  rwa [show S=U from funext fun x => propext ⟨su x,all x (d.complete x)⟩] at e

theorem lift_card (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, W z → ∃ x, x+x=z) {b c r : Nat}
    (bU : sz d U = 2^b) (cV : sz d V = 2^c) (rW : sz d W = 2^r) :
    lifts d U V = 2^(b*(r-c)) := by
  obtain ⟨t,et,ct⟩ := lift_power d u v uv wv onto
  have cr : c ≤ r := by
    have e := sz_mono (d := d) wv
    rw [cV,rW] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have e : t=b := Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_eq (et.symm.trans bU))) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq (bU.symm.trans et)))
  rw [e,cV,rW,← Nat.pow_mul,← Nat.pow_mul] at ct
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := c*b) (by decide : 0 < 2))
  rw [ct,← Nat.pow_add,show b*(r-c)+c*b=r*b by
    rw [Nat.mul_comm b,← Nat.add_mul,Nat.sub_add_cancel cr]]

omit [IntModule A] in
theorem difference_sz (d : Domain A) (sub : ∀ x, S x → U x) :
    sz d (fun x => U x ∧ ¬ S x) = sz d U - sz d S := by
  have eq : U = fun x => (U x ∧ ¬ S x) ∨ S x := by
    funext x
    apply propext
    grind
  have h := congrArg (sz d) eq
  rw [sz_union (fun _ e => e.2)] at h
  omega

def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k

def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) :=
  Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size

/-- Binary Gaussian coefficients with a prescribed common subspace. -/
theorem subspace_count (d : Domain A) {S T : A → Prop} (s : Base S)
    (t : Base T) (wt : ∀ x, T x → W x) (st : ∀ x, S x → T x)
    {n k : Nat} (kn : k ≤ n) (size : sz d T = 2^n * sz d S) :
    sz (predicates d) (subs d S T (2^k * sz d S)) = gauss n k := by
  induction k generalizing S n with
  | zero =>
    rw [gauss,Nat.pow_zero,Nat.one_mul]
    exact sz_unique S ⟨s,fun _ a => a,st,rfl⟩
      (fun _ h => (eq_of_incl h.2.1 h.2.2.2.symm).symm)
  | succ k ih =>
    obtain _|n := n
    · omega
    let p := subs d S T (2^(k+1) * sz d S)
    let R (U : A → Prop) (z : A) := p U ∧ U z ∧ ¬ S z
    have hleft : (predicates d).sum (fun U => sz d (R U)) =
        sz (predicates d) p * ((2^(k+1)-1)*sz d S) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro U
      by_cases h : p U
      · have e := difference_sz d h.2.1
        rw [h.2.2.2,← Nat.one_mul (sz d S)] at e
        simpa [R,h,ind,sz,Nat.sub_mul] using e
      · have he : ind (R U) = fun _ => 0 := by funext x;simp [ind,R,h]
        simp [he,ind,h,Domain.const]
    have hright : d.sum (fun z => sz (predicates d) (fun U => R U z)) =
        sz d (fun z => T z ∧ ¬ S z) * gauss n k := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro z
      by_cases h : T z ∧ ¬ S z
      · have b := adjoin_base s (z := z) (by rw [wt z h.1];exact s.zero)
        have bt : ∀ x, adjoin S z x → T x := by
          rintro x (hx|hx)
          · exact st x hx
          · have e := t.plus (st _ hx) h.1
            rwa [show x-z+z=x by grind] at e
        have szb := adjoin_size d s h.2
        have hs : sz d T = 2^n * sz d (adjoin S z) := by
          rw [size,szb,Nat.pow_succ,Nat.mul_assoc]
        have e := ih b bt (n := n) (by omega) hs
        have eq : (fun U => R U z) = subs d (adjoin S z) T (2^k * sz d (adjoin S z)) := by
          rw [szb,← Nat.mul_assoc,← Nat.pow_succ]
          funext U
          apply propext
          constructor
          · rintro ⟨hu,hz,_⟩
            refine ⟨hu.1,?_,hu.2.2⟩
            rintro x (hx|hx)
            · exact hu.2.1 _ hx
            · have a := hu.1.plus (hu.2.1 _ hx) hz
              rwa [show x-z+z=x by grind] at a
          · rintro ⟨hu,a,r⟩
            exact ⟨⟨hu,fun x hx => a x (.inl hx),r⟩,
              a _ (.inr (by rw [show z-z=0 by grind];exact s.zero)),h.2⟩
        rw [eq]
        simpa [ind,h,sz] using e
      · have he : ind (fun U => R U z) = fun _ => 0 := by
          funext U
          apply ite_eq_right
          exact fun a => h ⟨a.1.2.2.1 z a.2.1,a.2.2⟩
        simp [he,h,ind,Domain.const]
    have eq : (predicates d).sum (fun U => sz d (R U)) =
        d.sum (fun z => sz (predicates d) (fun U => R U z)) :=
      Domain.swap _ _ (fun U z => ind (R U) z)
    rw [hleft,hright,difference_sz d st,size,← Nat.mul_assoc] at eq
    have hp : 0 < sz d S := sz_pos _ s.zero
    have hp' : 0 < 2^(k+1)-1 := by
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega
    have he : sz (predicates d) p * (2^(k+1)-1) = gauss n k * (2^(n+1)-1) := by
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [eq,Nat.mul_assoc,Nat.sub_mul (2^(n+1)),Nat.one_mul,Nat.mul_comm]
    rw [gauss,Nat.add_sub_cancel,← he,Nat.mul_div_cancel _ hp']

def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) :=
  Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c

theorem sum_over_flags (d : Domain A) {E : A → Prop}
    (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) (b c : Nat) :
    sz (predicates d) (classAt d E b c) =
      (predicates d).sum (fun V => if subs d E W (2^c) V then
        (predicates d).sum (fun U => if subs d (fun x => x=0) V (2^b) U then
          lifts d U V else 0) else 0) := by
  unfold sz
  rw [Domain.split _ (predicates d) soc]
  apply Domain.congr
  intro V
  rw [Domain.split _ (predicates d) dbl]
  rw [show (if subs d E W (2^c) V then (predicates d).sum (fun U =>
    if subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) else 0) =
    (predicates d).sum (fun U => if subs d E W (2^c) V ∧
      subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) by
        by_cases hv : subs d E W (2^c) V <;> simp [hv,Domain.const]]
  apply Domain.congr
  intro U
  by_cases hv : subs d E W (2^c) V ∧ subs d (fun x => x=0) V (2^b) U
  · rw [ite_eq_left hv]
    apply Domain.congr
    intro H
    by_cases hu : dbl H = U ∧ soc H = V
    · have e : (∀ x, E x → H x) := fun x hx => (show soc H x by
        rw [hu.2]; exact hv.1.2.1 _ hx).1
      simp [ind,realization,hu.1,hu.2,classAt,hv.1.2.2.2,hv.2.2.2.2]
      simp only [and_iff_left e]
    · by_cases h : dbl H = U
      · have k : soc H ≠ V := fun a => hu ⟨h,a⟩
        simp [h,k,ind,realization]
      · simp [h,ind,realization]
  · rw [ite_eq_right hv]
    refine Eq.trans ?_ (show (predicates d).sum (fun _ => 0) = 0 by simp [Domain.const])
    apply Domain.congr
    intro H
    by_cases h : dbl H = U ∧ soc H = V
    · have hh : ¬ classAt d E b c H := by
        rintro ⟨a,e,bb,cc⟩
        apply hv
        rw [← h.1,← h.2]
        exact ⟨⟨soc_base a,fun x hx => ⟨e x hx,we x hx⟩,fun _ hx => hx.2,cc⟩,
          ⟨dbl_base a,by rintro _ rfl;exact (dbl_base a).zero,flag four a,bb⟩⟩
      simp [ind,hh]
    · simp only [ind]; grind

/-- The type count before choosing the external coset. -/
theorem flag_count (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x)
    (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z)
    {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r)
    (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) :
    sz (predicates d) (classAt d E b c) =
    gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)) := by
  have outer := subspace_count d e wbase (fun _ h => h) we
    (Nat.sub_le_sub_right cr m) (by rw [me,rw',← Nat.pow_add,Nat.sub_add_cancel (Nat.le_trans mc cr)])
  rw [me,← Nat.pow_add,Nat.sub_add_cancel mc] at outer
  rw [sum_over_flags d four we,← outer,Nat.mul_assoc]
  unfold sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro V
  by_cases hv : subs d E W (2^c) V
  · rw [ite_eq_left hv,ind,ite_eq_left hv,Nat.one_mul]
    have z : Base (fun x : A => x=0) := ⟨rfl,by grind,by grind⟩
    have inner := subspace_count d z hv.1 hv.2.2.1
      (by rintro _ rfl;exact hv.1.zero) bc (by rw [sz_one,Nat.mul_one,hv.2.2.2])
    rw [sz_one,Nat.mul_one] at inner
    rw [← inner]
    unfold sz
    rw [← Domain.mulRight]
    apply Domain.congr
    intro U
    by_cases hu : subs d (fun x => x=0) V (2^b) U
    · have a := lift_card d hu.1 hv.1 hu.2.2.1 hv.2.2.1 onto hu.2.2.2 hv.2.2.2 rw'
      simp [hu,ind,a]
    · simp [hu,ind]
  · simp [hv,ind]

theorem cardinal_square (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) : d.card = sz d W * sz d W := by
  have h : Base (fun _ : A => True) := ⟨trivial,by intros; trivial,by intros;trivial⟩
  have e : dbl (fun _ : A => True) = W := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,_,rfl⟩
      exact four y
    · intro hx
      obtain ⟨y,rfl⟩ := onto _ hx
      exact ⟨y,trivial,rfl⟩
  have f : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
  simpa only [sz_full,e,f] using subgroup_size d h

def weight (d : Domain A) (E : A → Prop) (b c : Nat) :=
  (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)

theorem flag_weight (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x)
    (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z)
    {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r)
    (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) :
    weight d E b c = gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)+2*r-b-c) := by
  rw [show b*(r-c)+2*r-b-c=b*(r-c)+(2*r-b-c) by omega,Nat.pow_add,← Nat.mul_assoc,
    ← flag_count d e we four onto me rw' bc mc cr]
  unfold weight sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro H
  by_cases h : classAt d E b c H
  · rw [ite_eq_left h,ind,ite_eq_left h,Nat.one_mul]
    change d.card / sz d H = _
    rw [subgroup_size d h.1,h.2.2.2,h.2.2.1,cardinal_square d four onto,rw',
      ← Nat.pow_add,← Nat.pow_add,show r+r=2*r-b-c+(c+b) by omega,Nat.pow_add]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))
  · simp [h,ind]

def favorable (d : Domain A) (T : A → Prop) :=
  d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))

/-- Pulling back uniform coset choices to uniform representatives gives
the exact fraction |T ∩ W|/|W|. The event is constant on the two cosets. -/
theorem double_test (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (T : A → Prop) :
    favorable d T * sz d W = d.card^2 * sz d (soc T) := by
  have h : Base (fun _ : A => True) := ⟨trivial,by intros;trivial,by intros;trivial⟩
  have a : sz d (fun x => T (x+x)) = sz d W * sz d (soc T) := by
    apply uniform_fibers d d (fun x => x+x) _ _ _ (fun x hx => ⟨hx,four x⟩)
    rintro y ⟨hy,wy⟩
    obtain ⟨x,ex⟩ := onto _ wy
    have e : (fun a => T (a+a) ∧ a+a=y) = (fun a => True ∧ a+a=y) := by
      funext a
      apply propext
      grind
    have f : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
    rw [e,← f]
    exact fiber_size d h ⟨x,trivial,ex⟩
  have aux (y : A) : sz d (fun x => T ((x-y)+(x-y))) = sz d W * sz d (soc T) :=
    (translate_sz d (fun x => T (x+x)) y).trans a
  unfold favorable
  simp only [aux,d.const,Nat.pow_two]
  rw [cardinal_square d four onto]
  grind

end
end Dicyclic.Flags

end
section -- LiftRestricted

/-! Count lifts inside an arbitrary abelian group of exponent dividing four.
It suffices that the specified double subgroup lie inside the image of doubling. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
theorem lift_power_restricted (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, U z → ∃ x, x+x=z) :
    ∃ b : Nat, sz d U = 2^b ∧ lifts d U V * (sz d V)^b = (sz d W)^b := by
  have aux (xs : List A) :
      ∃ S : A → Prop, Base S ∧ (∀ x, S x → U x) ∧ (∀ x, x ∈ xs → U x → S x) ∧
        ∃ b : Nat, sz d S = 2^b ∧ lifts d S V * (sz d V)^b = (sz d W)^b := by
    induction xs with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl;exact u.zero,
        by simp,0,?_,?_⟩
      · exact sz_one _ _
      · simp [lift_zero d v wv]
    | cons z xs ih =>
      obtain ⟨S,s,su,all,b,szs,ct⟩ := ih
      by_cases h : U z ∧ ¬ S z
      · have vz := uv _ h.1
        have wz := wv _ vz
        refine ⟨adjoin S z,adjoin_base s (by rw [wz];exact s.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact su _ hx
          · have he := u.plus (su _ hx) h.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact s.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d s h.2,szs,Nat.pow_succ,Nat.mul_comm]
        · rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((sz d V)^b),
            ← Nat.mul_assoc,lift_step d s h.2 vz (onto _ h.1),
            Nat.mul_right_comm,ct]
      · refine ⟨S,s,su,?_,b,szs,ct⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => h ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨S,_,su,all,e⟩ := aux d.items
  rwa [show S=U from funext fun x => propext ⟨su x,all x (d.complete x)⟩] at e

theorem lift_card_restricted (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, U z → ∃ x, x+x=z) {b c r : Nat}
    (bU : sz d U = 2^b) (cV : sz d V = 2^c) (rW : sz d W = 2^r) :
    lifts d U V = 2^(b*(r-c)) := by
  obtain ⟨t,et,ct⟩ := lift_power_restricted d u v uv wv onto
  have cr : c ≤ r := by
    have e := sz_mono (d := d) wv
    rw [cV,rW] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have e : t=b := Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_eq (et.symm.trans bU))) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq (bU.symm.trans et)))
  rw [e,cV,rW,← Nat.pow_mul,← Nat.pow_mul] at ct
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := c*b) (by decide : 0 < 2))
  rw [ct,← Nat.pow_add,show b*(r-c)+c*b=r*b by
    rw [Nat.mul_comm b,← Nat.add_mul,Nat.sub_add_cancel cr]]


def rangeTwo (x : A) := dbl (fun _ => True) x

theorem range_base : Base (@rangeTwo A _) :=
  dbl_base ⟨trivial,fun _ _ => trivial,fun _ => trivial⟩

theorem range_le (four : ∀ x : A, W (x+x)) : ∀ x : A, rangeTwo x → W x := by
  rintro _ ⟨x,_,rfl⟩
  exact four x

theorem soc_range (d : Domain A) :
    d.card = sz d W * sz d rangeTwo := by
  have ht := subgroup_size d (H := fun _ => True)
    ⟨trivial,fun _ _ => trivial,fun _ => trivial⟩
  rw [sz_full, show soc (fun _ : A => True) = W from
    funext fun _ => propext (and_iff_right trivial)] at ht
  exact ht

theorem lifts_trivial (d : Domain A) (h : ¬ ∀ x, U x → rangeTwo x) :
    lifts d U V = 0 := by
  apply zero_all
  intro H
  apply ite_eq_right
  rintro ⟨_,rfl,_⟩
  apply h
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,trivial,rfl⟩

theorem range_count (d : Domain A) (four : ∀ x : A, W (x+x))
    {n r b c : Nat} (nn : sz d rangeTwo = 2^n) (rr : sz d W = 2^r)
    (bn : b ≤ n) (bc : b ≤ c) (cr : c ≤ r) :
    sz (predicates d) (classAt d (fun x => x=0) b c) =
    gauss n b * gauss (r-b) (c-b) * 2^(b*(r-c)) := by
  let Z := fun x : A => x=0
  have hz : Base Z := ⟨rfl,by unfold Z; grind,by unfold Z; grind⟩
  have hw : ∀ x, Z x → W x := by rintro _ rfl; exact wbase.zero
  have outer := subspace_count d hz range_base (range_le four)
    (by rintro _ rfl; exact range_base.zero) bn (by unfold Z; rw [sz_one,Nat.mul_one,nn])
  rw [show sz d Z = 1 from sz_one _ _, Nat.mul_one] at outer
  rw [sum_over_flags d four hw,← outer,Nat.mul_assoc]
  let F := fun V U => if subs d Z W (2^c) V ∧ subs d Z V (2^b) U then lifts d U V else 0
  have eq : (predicates d).sum (fun V => if subs d Z W (2^c) V then
      (predicates d).sum (fun U => if subs d Z V (2^b) U then lifts d U V else 0) else 0) =
      (predicates d).sum (fun V => (predicates d).sum (F V)) := by
    apply Domain.congr
    intro V
    by_cases h : subs d Z W (2^c) V <;> simp [F,h,Domain.const]
  rw [eq,Domain.swap]
  unfold sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro U
  by_cases hu : subs d Z rangeTwo (2^b) U
  · rw [ind,ite_eq_left hu,Nat.one_mul]
    have hv := subspace_count d hu.1 wbase (fun _ h => h)
      (fun x hx => range_le four x (hu.2.2.1 x hx))
      (Nat.sub_le_sub_right cr b)
      (by rw [hu.2.2.2,rr,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_trans bc cr)])
    rw [hu.2.2.2,← Nat.pow_add,Nat.sub_add_cancel bc] at hv
    rw [← hv]
    unfold sz
    rw [← Domain.mulRight]
    apply Domain.congr
    intro V
    have he : subs d Z W (2^c) V ∧ subs d Z V (2^b) U ↔ subs d U W (2^c) V :=
      ⟨fun h => ⟨h.1.1,h.2.2.2.1,h.1.2.2⟩,
       fun h => ⟨⟨h.1,fun x hx => h.2.1 x (hu.2.1 x hx),h.2.2⟩,
         hu.1,hu.2.1,h.2.1,hu.2.2.2⟩⟩
    by_cases hv' : subs d U W (2^c) V
    · have he' := lift_card_restricted d hu.1 hv'.1 hv'.2.1 hv'.2.2.1
        (by intro z h; obtain ⟨x,_,hx⟩ := hu.2.2.1 z h; exact ⟨x,hx⟩)
        hu.2.2.2 hv'.2.2.2 rr
      simp [F,ind,he,hv',he']
    · simp [F,ind,he,hv']
  · rw [ind,ite_eq_right hu,Nat.zero_mul]
    apply zero_all
    intro V
    unfold F
    split
    next h =>
      exact lifts_trivial d (fun h' => hu ⟨h.2.1,h.2.2.1,h',h.2.2.2.2⟩)
    next => rfl

end
end Dicyclic.Flags

end
section -- CyclicLimits

/-!
Cyclic counts and uniform convergence for the inversion extension.
The quotient is given by additive coordinates. Its two-torsion and the
two possible orders of the kernel are counted inside the proof.
-/
namespace Dicyclic.CyclicLimits

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section

variable {A B : Type} [IntModule A] [IntModule B] {z : A}

theorem twice (a : A) : (2 : Nat) • a = a+a := by
  rw [show (2 : Nat)=1+1 from rfl, NatModule.add_nsmul, NatModule.one_nsmul]

def ExpFour (A : Type) [IntModule A] := ∀ a : A, (4 : Nat) • a = 0

theorem span_eq (D : Domain A) (x : A) : cyc x = span x := by
  funext y
  apply propext
  constructor
  · rintro ⟨k,rfl⟩ U hU hx
    exact hU.nat_mem k hx
  · exact fun h => h _ (cycPt D x).property (self_cyc x)

def gen (D : Domain A) (z x : A) : CyclicPoint z :=
  ⟨cycPt D x, (inner_cyclic_iff z).mpr ⟨x,span_eq D x⟩⟩

theorem gen_surj (D : Domain A) (z : A) : Function.Surjective (gen D z) := by
  intro u
  obtain ⟨x,hx⟩ := (inner_cyclic_iff z).mp u.property
  exact ⟨x, Subtype.ext (Subtype.ext ((span_eq D x).trans hx.symm))⟩

theorem gen_twice (D : Domain A) (z x : A) (h : ExpFour A) :
    gen D z x ≠ gen D z (x+x) ∨ x = 0 := by
  by_cases he : gen D z x = gen D z (x+x)
  · right
    have hh := congrArg (fun u : CyclicPoint z => u.val.val) he
    change cyc x = cyc (x+x) at hh
    obtain ⟨i,hi⟩ := show cyc (x+x) x by rw [← hh]; exact self_cyc x
    have hk : (2:Nat) • (x+x) = 0 := by
      rw [← twice, ← NatModule.mul_nsmul]
      exact h x
    rw [← period_reduce hk] at hi
    rcases (show i%2=0 ∨ i%2=1 by omega) with h0|h1
    · rw [h0, NatModule.zero_nsmul] at hi
      exact hi.symm
    · rw [h1, NatModule.one_nsmul] at hi
      grind
  · exact .inl he

theorem gen_iff (D : Domain A) (z x y : A) (h : ExpFour A) :
    gen D z x = gen D z y ↔ y=x ∨ y= -x := by
  constructor
  · intro he
    have hh := congrArg (fun u : CyclicPoint z => u.val.val) he
    change cyc x = cyc y at hh
    obtain ⟨i,hi⟩ := show cyc x y by rw [hh]; exact self_cyc y
    rw [← period_reduce (h x)] at hi
    rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=2+1 by omega) with h0|h1|h2|h3
    · rw [h0, NatModule.zero_nsmul] at hi
      subst y
      obtain ⟨j,hj⟩ := show cyc 0 x by rw [← hh]; exact self_cyc x
      rw [NatModule.nsmul_zero] at hj
      exact .inl hj
    · rw [h1, NatModule.one_nsmul] at hi
      exact .inl hi.symm
    · rw [h2, twice] at hi
      subst y
      have := gen_twice D z x h
      grind
    · rw [h3, NatModule.add_one_nsmul, twice] at hi
      have hf := h x
      rw [show (4 : Nat)=2+2 from rfl, NatModule.add_nsmul, twice] at hf
      grind
  · rintro (rfl | rfl)
    · rfl
    apply Subtype.ext
    apply Subtype.ext
    change cyc x = cyc (-x)
    rw [span_eq D, span_eq D]
    funext y
    exact propext ⟨fun h U hU hx => h _ hU (by have hh := hU.neg hx; rwa [show - -x = x by grind] at hh),
      fun h U hU hx => h _ hU (hU.neg hx)⟩


/-- Each generator is given weight one, plus one for each self-inverse generator. -/
theorem cyclic_size (D : Domain A) (z : A) (h : ExpFour A) :
    2 * (cyclicInternal D z).card = D.card + tor D 2 := by
  let w := fun x : A => 1 + ind (torsion A 2).val x
  have hw : D.sum w = D.card + tor D 2 :=
    D.add (fun _ => 1) (ind (torsion A 2).val)
  rw [← hw, D.split (cyclicInternal D z) (gen D z), Nat.mul_comm, ← Domain.const]
  apply Domain.congr
  intro s
  obtain ⟨x,rfl⟩ := gen_surj D z s
  have hc : ∀ y, gen D z y = gen D z x ↔ x=y ∨ -x=y := by
    intro y
    rw [eq_comm, gen_iff D z x y h]
    grind
  have he : D.sum (fun y => if gen D z y = gen D z x then w y else 0) =
      D.sum (fun y => (if x=y then 1 else 0) + (if -x=y then 1 else 0)) := by
    apply D.congr
    intro y
    change (if gen D z y = gen D z x then 1 + (if (2:Nat) • y = 0 then 1 else 0) else 0) = _
    rw [twice]
    simp only [hc]
    have h0 : y+y=0 ↔ -y=y := by grind
    have h1 : -x=y ↔ x= -y := by grind
    simp only [h0,h1]
    grind
  rw [he, D.add, D.single x (fun _ => 1), D.single (-x) (fun _ => 1)]

theorem card_of_bij {X Y : Type} (D : Domain X) (E : Domain Y)
    (f : X → Y) (hi : Function.Injective f) (hs : Function.Surjective f) :
    D.card = E.card := by
  rw [← sz_full D, sz_inj D E f _ (fun _ _ _ _ he => hi he), ← sz_full E]
  congr 1
  funext y
  obtain ⟨x,rfl⟩ := hs y
  exact propext ⟨fun _ => trivial, fun _ => ⟨x,trivial,rfl⟩⟩

theorem inj_proj (p : Projection z B) (hz : z=0) : Function.Injective p.map := by
  intro x y he
  have h := p.kernel (x-y)
  rw [p.map_minus] at h
  unfold squareSpan at h
  grind

theorem kernel_size (D : Domain A) (E : Domain B) (p : Projection z B) :
    D.card = (if z=0 then 1 else 2) * E.card ∧
    tor D 2 ≤ (if z=0 then 1 else 2) * tor E 2 := by
  have h : ∀ x, (torsion A 2).val x → (torsion B 2).val (p.map x) := by
    intro x hx
    change (2:Nat) • p.map x = 0
    rw [← map_smul, show (2:Nat) • x = 0 from hx, p.map_zero]
  split
  next hz =>
    rw [Nat.one_mul, Nat.one_mul]
    refine ⟨card_of_bij D E p.map (inj_proj p hz) p.surj,?_⟩
    unfold tor size
    rw [sz_inj D E p.map _ (fun _ _ _ _ he => inj_proj p hz he)]
    apply sz_mono
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  next hz =>
    refine ⟨quotient_card D E p hz,?_⟩
    unfold tor size
    rw [← pre_card D E p hz]
    exact sz_mono h


theorem tor_bij (D : Domain A) (E : Domain B) (f : A → B)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (ha : ∀ a b, f (a+b) = f a + f b) : tor D 2 = tor E 2 := by
  unfold tor size
  rw [sz_inj D E f _ (fun _ _ _ _ he => hi he)]
  congr 1
  funext y
  obtain ⟨x,rfl⟩ := hs y
  have h0 : f 0 = 0 := by
    have hh := ha 0 0
    rw [AddCommMonoid.zero_add] at hh
    grind
  have ht : ∀ x, (torsion A 2).val x ↔ (torsion B 2).val (f x) := by
    intro x
    change (2:Nat) • x = 0 ↔ (2:Nat) • f x = 0
    rw [twice,twice,← ha, ← h0]
    exact ⟨congrArg f, fun h => hi h⟩
  apply propext
  constructor
  · rintro ⟨a,ha,he⟩
    rw [← he]
    exact (ht a).mp ha
  · exact fun h => ⟨x,(ht x).mpr h,rfl⟩

variable {j n m : Nat}
def consFin (x : A × (Fin j → A)) : Fin (j+1) → A := Fin.cases x.1 x.2

omit [IntModule A] in
theorem cons_inj : Function.Injective (consFin (A := A) (j := j)) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := fun i : Fin j => congrFun h i.succ
  simp only [consFin,Fin.cases_zero,Fin.cases_succ] at h0 h1
  exact Prod.ext h0 (funext h1)

omit [IntModule A] in
theorem cons_surj : Function.Surjective (consFin (A := A) (j := j)) := by
  intro f
  refine ⟨(f 0,fun i => f i.succ),?_⟩
  funext i
  cases i using Fin.cases <;> simp [consFin]

theorem cons_add (x y : A × (Fin j → A)) :
    consFin (x+y) = consFin x + consFin y := by
  funext i
  change consFin (x+y) i = consFin x i + consFin y i
  cases i using Fin.cases <;> simp only [consFin,Fin.cases_zero,Fin.cases_succ] <;> rfl

def vectors (D : Domain A) : (j : Nat) → Domain (Fin j → A)
  | 0 => ⟨[0], by simp, fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | j+1 => ontoDomain (prodDomain D (vectors D j)) consFin cons_surj

theorem vectors_card (D : Domain A) (j : Nat) :
    (vectors D j).card = D.card ^ j ∧ tor (vectors D j) 2 = tor D 2 ^ j := by
  induction j with
  | zero =>
    have h0 : (vectors D 0).card = 1 := by rw [card_eq_length]; rfl
    have h1 : 0 < tor (vectors D 0) 2 := size_pos _ _
    have h2 : tor (vectors D 0) 2 ≤ (vectors D 0).card := sz_le _ _
    rw [Nat.pow_zero,Nat.pow_zero]
    omega
  | succ j ih =>
    have h0 := card_of_bij (prodDomain D (vectors D j)) (vectors D (j+1)) consFin
      cons_inj cons_surj
    have h1 := tor_bij (prodDomain D (vectors D j)) (vectors D (j+1)) consFin
      cons_inj cons_surj cons_add
    rw [← h0, ← h1, product_card D (vectors D j), tor_product, ih.1, ih.2, Nat.pow_succ,
      Nat.pow_succ, Nat.mul_comm D.card, Nat.mul_comm (tor D 2)]
    exact ⟨rfl,rfl⟩

abbrev Coordinates (n m : Nat) := (Fin n → Fin 4) × (Fin m → Fin 2)

def OfType (B : Type) [IntModule B] (n m : Nat) :=
  ∃ f : Coordinates n m → B, Function.Injective f ∧ Function.Surjective f ∧
    ∀ a b, f (a+b) = f a + f b

theorem type_sizes (E : Domain B) (hb : OfType B n m) :
    tor E 2 = 2^(n+m) ∧ E.card = 2^n * tor E 2 := by
  let D := vectors (finDom 4) n
  let H := vectors (finDom 2) m
  obtain ⟨f,hi,hs,ha⟩ := hb
  have h0 := vectors_card (finDom 4) n
  have h1 := vectors_card (finDom 2) m
  have ht4 : tor (finDom 4) 2 = 2 := tor_cyclic (by decide)
  have ht2 : tor (finDom 2) 2 = 2 := tor_cyclic (by decide)
  rw [fin_card, ht4] at h0
  rw [fin_card,ht2] at h1
  rw [← card_of_bij (prodDomain D H) E f hi hs, ← tor_bij (prodDomain D H) E f hi hs ha,
    product_card D H, tor_product]
  unfold D H
  rw [h0.1,h0.2,h1.1,h1.2,Nat.pow_add, show (4:Nat) = 2*2 from rfl, Nat.mul_pow,
    Nat.mul_assoc]
  exact ⟨rfl,rfl⟩


/-- The selected family enumerates the cyclic subgroups by the intrinsic
inner selection and the quotient parametrization of cyclic outside subgroups. -/
def family (D : Domain A) (E : Domain B) (p : Projection z B) :=
  combined (inside (cyclicInternal D z)) (cyclicExt p E)

def degree (D : Domain A) (E : Domain B) (p : Projection z B) : Rat :=
  (pairs z (family D E p) : Rat) / ((family D E p (fun _ => 1))^2 : Nat)

theorem pair_identity (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z+z=0) :
    let s := family D E p (fun _ => 1)
    s = (cyclicInternal D z).card + E.card ∧
    pairs z (family D E p) + E.card^2 = s^2 + E.card * tor E 2 := by
  have h := cyclic_count p hz (cyclicInternal D z) E
  refine ⟨h.1,?_⟩
  have ht : E.sum Model.doubleZero = tor E 2 := by
    apply E.congr
    intro x
    change (if x+x=0 then 1 else 0) = (if (2:Nat) • x=0 then 1 else 0)
    simp [twice]
  unfold family
  rw [h.1,h.2,ht]
  grind

theorem error_count {b t u s p q g d : Nat} (hq : q^2 = d+4) (h8 : 8 ≤ q^2)
    (hb : b = g*u) (ht : t ≤ 2*u) (hs : 2*s=q*b+t) (hbs : b ≤ s)
    (hp : p+b^2=s^2+b*u) :
    d*s^2 ≤ q^2*p ∧ g * (q^2*p) ≤ g * (d*s^2) + 2*(q^2*s^2) := by
  have he : q^2*p = d*s^2 + (t*(2*s+q*b) + q^2*(b*u)) := by
    have hh := congrArg (fun n : Nat => n^2) hs
    grind
  have h1 := Nat.mul_le_mul ht (show 2*s+q*b ≤ 4*s by omega)
  have h2 := Nat.mul_le_mul_right (s*u) h8
  have h3 := Nat.mul_le_mul_left (q^2) (Nat.mul_le_mul_right u hbs)
  have h4 : t*(2*s+q*b) + q^2*(b*u) ≤ 2*q^2*(s*u) := by
    rw [show 2*u*(4*s) = 8*(s*u) by grind] at h1
    rw [Nat.mul_assoc 2]
    omega
  have h5 := Nat.mul_le_mul_left g h4
  have h6 := Nat.mul_le_mul_left (2*q^2*s) hbs
  rw [show g*(2*q^2*(s*u)) = (2*q^2*s)*b by rw [hb]; grind] at h5
  rw [show 2*q^2*s*s = 2*(q^2*s^2) by grind] at h6
  rw [he, Nat.mul_add g]
  omega


theorem ratio_error {r d p s g : Nat} (hr : 0 < r) (hs : 0 < s)
    (h : d*s ≤ r*p ∧ g * (r*p) ≤ g * (d*s) + 2*(r*s)) :
    (d:Rat) / r ≤ (p:Rat) / s ∧
    (g:Rat) * ((p:Rat) / s - (d:Rat) / r) ≤ 2 := by
  have hs' : 0 < (s : Rat) := Rat.natCast_pos.mpr hs
  have hr' : 0 < (r : Rat) := Rat.natCast_pos.mpr hr
  have h1 := Rat.natCast_le_natCast.mpr h.1
  have h2 := Rat.natCast_le_natCast.mpr h.2
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h1 h2
  have h3 := Rat.div_mul_cancel (a := (p:Rat)) (show (s:Rat) ≠ 0 by grind)
  have h4 := Rat.div_mul_cancel (a := (d:Rat)) (show (r:Rat) ≠ 0 by grind)
  have e1 : (p:Rat) / s * ((s:Rat)*r) = (r:Rat)*p := by rw [← Rat.mul_assoc,h3,Rat.mul_comm]
  have e2 : (d:Rat) / r * ((s:Rat)*r) = (d:Rat)*s := by rw [Rat.mul_comm (s:Rat), ← Rat.mul_assoc,h4]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hs' hr')
  · rw [e1,e2]; exact h1
  · have sub_mul (x y z : Rat) : (x-y)*z = x*z-y*z := by grind
    rw [Rat.mul_assoc,sub_mul,e1,e2]
    clear h3 h4 e1 e2
    grind

def target (z : A) : Rat := if z=0 then 5/9 else 3/4

theorem uniform_bound (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z+z=0) (h : ExpFour A) (hb : OfType B n m) :
    target z ≤ degree D E p ∧
    (2:Rat)^n * (degree D E p - target z) ≤ 2 := by
  let s := family D E p (fun _ => 1)
  have hs := (pair_identity D E p hz).1
  have hbs : E.card ≤ s := by unfold s; rw [hs]; omega
  have hspos : 0 < s := Nat.lt_of_lt_of_le (by rw [← sz_full]; exact sz_pos 0 trivial) hbs
  have hs2 := Nat.mul_pos hspos hspos
  rw [← Nat.pow_two] at hs2
  have ht := (type_sizes E hb).2
  have hk := kernel_size D E p
  have hc := cyclic_size D z h
  have hp := (pair_identity D E p hz).2
  change pairs z (family D E p) + E.card^2 = s^2 + E.card * tor E 2 at hp
  change s = _ at hs
  have hn : (2:Rat)^n = ((2^n : Nat) : Rat) := by rw [Rat.natCast_pow, Rat.natCast_ofNat]
  rw [hn]
  unfold degree target
  split
  next hz0 =>
    rw [ite_eq_left hz0] at hk
    have h0 := error_count (q := 3) (d := 5) (t := tor D 2) rfl (by decide)
      ht (by omega) (by omega) hbs hp
    have h1 := ratio_error (by decide : 0 < (3:Nat)^2) hs2 h0
    rw [show ((5:Nat):Rat) / ↑((3:Nat)^2) = 5/9 by decide +kernel] at h1
    exact h1
  next hzn =>
    rw [ite_eq_right hzn] at hk
    have h0 := error_count (q := 4) (d := 12) (t := tor D 2) rfl (by decide)
      ht (by omega) (by omega) hbs hp
    have h1 := ratio_error (by decide : 0 < (4:Nat)^2) hs2 h0
    rw [show ((12:Nat):Rat) / ↑((4:Nat)^2) = 3/4 by decide +kernel] at h1
    exact h1

theorem uniform_limit (ε : Rat) (hε : 0 < ε) :
    ∃ N : Nat, ∀ n m : Nat, N ≤ n →
      ∀ {A B : Type} [IntModule A] [IntModule B] {z : A}
        (D : Domain A) (E : Domain B) (p : Projection z B),
        z+z=0 → ExpFour A → OfType B n m →
        target z ≤ degree D E p ∧ degree D E p < target z + ε := by
  let N := (2/ε).floor.toNat
  refine ⟨N,fun n m hn A B _ _ z D E p hz h hb => ?_⟩
  obtain ⟨hl,hu⟩ := uniform_bound D E p hz h hb
  have h1 : ((2/ε).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold N at hn
    omega
  have h2 := Rat.lt_floor_add_one (2/ε)
  have h3 := Rat.natCast_le_natCast.mpr (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat,Rat.natCast_ofNat] at h3
  have h4 := (Rat.div_lt_iff hε).mp (show 2/ε < (2:Rat)^n by grind)
  refine ⟨hl, Rat.lt_of_mul_lt_mul_left (c := (2:Rat)^n) ?_ (by grind)⟩
  grind

end
end Dicyclic.CyclicLimits

end
section -- InternalBounds

/-!
Explicit constants for the internal contribution. The argument counts
subgroups in the original base and in the quotient by their two actual
dimensions. All bounds here are integral, including the half-rank rate.
-/
namespace Dicyclic.InternalBounds

open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section

variable {n m r b c : Nat}

theorem lower_gauss (h : b ≤ n) : 2^(b*(n-b)) ≤ gauss n b := by
  induction b generalizing n with
  | zero => simp [gauss]
  | succ b ih =>
    obtain _|n := n
    · omega
    have hb : b ≤ n := by omega
    have hu : 1 < 2^(b+1) := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    rw [gauss,Nat.add_sub_cancel,Nat.add_sub_add_right,Nat.add_mul,Nat.one_mul,Nat.pow_add,
      Nat.le_div_iff_mul_le (by omega),Nat.mul_assoc]
    apply Nat.mul_le_mul (ih hb)
    have he : 2^(n-b)*2^(b+1)=2^(n+1) := by rw [← Nat.pow_add,show n-b+(b+1)=n+1 by omega]
    have hp := Nat.two_pow_pos (n-b)
    rw [Nat.mul_sub,Nat.mul_one,he]
    omega

theorem upper_step {x y t q a : Nat} (ht : 1 ≤ t)
    (hx : x*t ≤ 4*(t-1)*a) (hy : y*(2*t-1) ≤ x*(2*t*q)) :
    y*(2*t) ≤ 4*(2*t-1)*(a*q) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*t-1 by omega)
  have h1 := Nat.mul_le_mul_right (2*t) hy
  have h2 := Nat.mul_le_mul_right (4*t*q) hx
  have h3 : (t-1)*(4*t) ≤ (2*t-1)*(2*t-1) := by
    obtain _|t := t
    · omega
    rw [show 2*(t+1)-1=2*t+1 by omega,Nat.add_sub_cancel]
    grind
  have h4 := Nat.mul_le_mul_left (4*a*q) h3
  rw [show y*(2*t)*(2*t-1)=y*(2*t-1)*(2*t) by grind]
  rw [show x*(2*t*q)*(2*t)=x*t*(4*t*q) by grind] at h1
  rw [show 4*(t-1)*a*(4*t*q) = 4*a*q*((t-1)*(4*t)) by grind] at h2
  rw [show 4*(2*t-1)*(a*q)*(2*t-1)=4*a*q*((2*t-1)*(2*t-1)) by grind]
  exact Nat.le_trans h1 (Nat.le_trans h2 h4)

theorem upper_pos (h : b+1 ≤ n) :
    gauss n (b+1)*2^(b+1) ≤ 4*(2^(b+1)-1)*2^((b+1)*(n-(b+1))) := by
  induction b generalizing n with
  | zero =>
    obtain _|n := n
    · omega
    simp [gauss,Nat.pow_succ]
    omega
  | succ b ih =>
    obtain _|n := n
    · omega
    have hb : b+1 ≤ n := by omega
    have hh := ih hb
    have he : 2*2^(b+1)*2^(n-(b+1)) = 2^(n+1) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hb, Nat.mul_comm, Nat.pow_succ]
    rw [Nat.add_sub_add_right, Nat.add_mul, Nat.one_mul, Nat.pow_add 2 ((b+1)*_),
      Nat.pow_succ 2 (b+1), Nat.mul_comm _ 2]
    apply upper_step (Nat.two_pow_pos _) hh
    rw [he, gauss,Nat.add_sub_cancel,Nat.mul_comm 2 (2^(b+1)), ← Nat.pow_succ]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem upper_gauss (h : b ≤ n) : gauss n b ≤ 4*2^(b*(n-b)) := by
  obtain _|b := b
  · simp [gauss]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (b+1))
  apply Nat.le_trans (upper_pos h)
  rw [Nat.mul_right_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)


def totalTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => totalTo f n + f (n+1)

theorem total_head (f : Nat → Nat) (n : Nat) :
    totalTo f (n+1) = f 0 + totalTo (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [totalTo, ih, totalTo, Nat.add_assoc]

theorem total_mul (f : Nat → Nat) (k n : Nat) :
    totalTo (fun i => k*f i) n = k * totalTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [totalTo,ih,totalTo,Nat.mul_add]

theorem total_le {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i ≤ g i) :
    totalTo f n ≤ totalTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [totalTo,totalTo]
    exact Nat.add_le_add (ih fun i hi => h _ (by omega)) (h _ (by omega))

theorem total_eq {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i = g i) :
    totalTo f n = totalTo g n :=
  Nat.le_antisymm (total_le fun i hi => Nat.le_of_eq (h i hi))
    (total_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem total_term (f : Nat → Nat) (h : b ≤ n) :
    f b ≤ totalTo f n := by
  induction n with
  | zero => rw [show b=0 by omega,totalTo]; omega
  | succ n ih =>
    rw [totalTo]
    by_cases he : b=n+1
    · rw [he]; omega
    · have := ih (by omega); omega

theorem total_zero {f : Nat → Nat} (h : ∀ i, i ≤ n → f i = 0) :
    totalTo f n = 0 := by
  induction n with
  | zero => exact h _ (by omega)
  | succ n ih => rw [totalTo, ih (fun i hi => h i (by omega)), h _ (by omega)]

theorem total_single (f : Nat → Nat) (h : b ≤ n) :
    totalTo (fun i => if i=b then f i else 0) n = f b := by
  induction n with
  | zero => simp [totalTo,show b=0 by omega]
  | succ n ih =>
    rw [totalTo]
    by_cases he : b=n+1
    · rw [total_zero (fun i hi => ite_eq_right (by omega)), he]
      simp
    · rw [ih (by omega), ite_eq_right (by omega), Nat.add_zero]

theorem total_sum {X : Type} (d : Domain X) (f : X → Nat → Nat) (n : Nat) :
    totalTo (fun i => d.sum fun x => f x i) n = d.sum fun x => totalTo (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [totalTo,ih,← d.add]
    rfl

def center (n : Nat) := n^2/4
def arc (n i : Nat) := 2^(i*(n-i))

theorem center_peak (n : Nat) : center n = (n/2)*(n-n/2) := by
  unfold center
  generalize h : n / 2 = k
  rcases (show n=2*k ∨ n=2*k+1 by omega) with he|he
  · rw [he,show 2*k-k=k by omega,show (2*k)^2 = (k*k)*4 by grind,Nat.mul_div_cancel _ (by decide)]
  · rw [he,show 2*k+1-k=k+1 by omega,show (2*k+1)^2 = 1+4*(k*(k+1)) by grind,
      Nat.add_mul_div_left _ _ (by decide),show 1/4=0 from rfl,Nat.zero_add]

theorem center_step (n : Nat) : center (n+1) = center n + (n+1)/2 := by
  rw [center_peak,center_peak]
  generalize h : n / 2 = k
  rcases (show n=2*k ∨ n=2*k+1 by omega) with he|he
  · rw [show (n+1)/2=k by omega,show n-k=k by omega,show n+1-k=k+1 by omega]
    grind
  · rw [show (n+1)/2=k+1 by omega,show n-k=k+1 by omega,show n+1-(k+1)=k+1 by omega]
    grind

theorem arc_step (n : Nat) :
    totalTo (arc (n+2)) (n+2) = 2 + 2^(n+1) * totalTo (arc n) n := by
  rw [totalTo,total_head]
  have he : totalTo (fun i => arc (n+2) (i+1)) n =
      totalTo (fun i => 2^(n+1) * arc n i) n := by
    apply total_eq
    intro i hi
    unfold arc
    rw [← Nat.pow_add,show n+2-(i+1)=n-i+1 by omega]
    congr 1
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  rw [he,total_mul]
  simp [arc]
  omega

theorem arc_bound (n : Nat) : totalTo (arc n) n + 2 ≤ 4 * 2^center n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain _|(_|n) := n
    · decide +kernel
    · decide +kernel
    have h := ih n (by omega)
    have hc : center (n+2) = center n + (n+1) := by rw [center_step,center_step n];omega
    rw [arc_step,hc,Nat.pow_add 2 (center n)]
    have h1 := Nat.mul_le_mul_left (2^(n+1)) h
    have h2 : 2 ≤ 2^(n+1) := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    rw [Nat.mul_add,show 2^(n+1)*(4*2^center n) = 4*(2^center n*2^(n+1)) by grind] at h1
    omega


variable {A B : Type} [IntModule A] [IntModule B]

structure Ranks (d : Domain A) (r n : Nat) : Prop where
  four : ∀ x : A, W (x+x)
  first : sz d W = 2^r
  second : sz d rangeTwo = 2^n

variable {d : Domain A}

theorem Ranks.le (h : Ranks d r n) : n ≤ r := by
  have ht := sz_mono (d := d) (range_le h.four)
  rw [h.first,h.second] at ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht

theorem Ranks.card (h : Ranks d r n) : d.card = 2^(r+n) := by
  rw [soc_range d,h.first,h.second,Nat.pow_add]

theorem dim_exists {H U : A → Prop} (d : Domain A) (h : Base H) (u : Base U)
    (incl : ∀ x, H x → U x) (hu : sz d U = 2^n) : ∃ b, b ≤ n ∧ sz d H = 2^b := by
  have hd : sz d H ∣ 2^n := by
    rw [← hu]
    exact ⟨_,size_sub d (s:=⟨_,h⟩) (t:=⟨_,u⟩) incl⟩
  obtain ⟨b,l,he,hl⟩ := two_part (sz_pos (d:=d) _ h.zero)
  have hl' : l ∣ 2^n := Nat.dvd_trans (by rw [he]; exact Nat.dvd_mul_left _ _) hd
  have hl1 := ((prime_two.coprime hl).symm.pow_right n).eq_one_of_dvd hl'
  rw [hl1,Nat.mul_one] at he
  have hb := sz_mono (d:=d) incl
  rw [hu,he] at hb
  exact ⟨b,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb,he⟩

theorem Ranks.dimensions (h : Ranks d r n) {H : A → Prop} (u : Base H) :
    ∃ b c, b ≤ n ∧ c ≤ r ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c := by
  obtain ⟨b,bn,hb⟩ := dim_exists d (dbl_base u) range_base
    (fun x hx => by obtain ⟨y,_,hy⟩ := hx; exact ⟨y,trivial,hy⟩) h.second
  obtain ⟨c,cr,hc⟩ := dim_exists d (soc_base u) wbase
    (fun _ hx => hx.2) h.first
  exact ⟨b,c,bn,cr,hb,hc⟩

def mass (k : Nat) (d : Domain A) :=
  (predicates d).sum (fun H => if Base H then (d.card / sz d H)^k else 0)

def cell (k : Nat) (d : Domain A) (b c : Nat) :=
  (predicates d).sum (fun H =>
    if classAt d (fun x => x=0) b c H then (d.card / sz d H)^k else 0)

theorem pow_inj {b c : Nat} : 2^b = 2^c ↔ b=c := by
  constructor
  · intro he
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq he))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq he.symm))
  · rintro rfl; rfl

theorem Ranks.partition (h : Ranks d r n) (k : Nat) :
    mass k d = totalTo (fun b => totalTo (cell k d b) r) n := by
  unfold mass cell
  simp only [total_sum]
  apply Domain.congr
  intro H
  by_cases u : Base H
  · obtain ⟨b,c,bn,cr,hb,hc⟩ := h.dimensions u
    have hc' (i j : Nat) : classAt d (fun x => x=0) i j H ↔ j=c ∧ i=b := by
      have h0 : ∀ x, x = 0 → H x := by rintro _ rfl; exact u.zero
      simp only [classAt,u,hb,hc,pow_inj]
      grind
    rw [ite_eq_left u]
    have ite_and (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] (a : Nat) :
        (if p ∧ q then a else 0) = if p then (if q then a else 0) else 0 := by split <;> grind
    simp only [hc',ite_and]
    have hs (i : Nat) :
        totalTo (fun j => if j=c then (if i=b then (d.card / sz d H)^k else 0) else 0) r =
        (if i=b then (d.card / sz d H)^k else 0) :=
      total_single (fun _ => if i=b then (d.card / sz d H)^k else 0) cr
    simp only [hs]
    exact (total_single (fun _ => (d.card / sz d H)^k) bn).symm
  · rw [ite_eq_right u]
    symm
    exact total_zero fun _ _ => total_zero fun _ _ => ite_eq_right fun hh => u hh.1

theorem Ranks.cell_value (h : Ranks d r n) (k : Nat)
    (bn : b ≤ n) (bc : b ≤ c) (cr : c ≤ r) :
    cell k d b c =
      gauss n b * gauss (r-b) (c-b) * 2^(b*(r-c) + k*((n-b)+(r-c))) := by
  rw [Nat.pow_add 2 (b*(r-c)),← Nat.mul_assoc,← range_count d h.four h.second h.first bn bc cr]
  unfold cell sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro H
  by_cases hH : classAt d (fun x => x=0) b c H
  · rw [ite_eq_left hH,ind,ite_eq_left hH,Nat.one_mul]
    change (d.card / sz d H)^k = _
    rw [subgroup_size d hH.1,hH.2.2.2,hH.2.2.1,h.card,← Nat.pow_add,
      show r+n=(n-b+(r-c))+(c+b) by omega,Nat.pow_add 2 (n-b+(r-c)),
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), ← Nat.pow_mul,Nat.mul_comm]
  · simp [hH,ind]

theorem Ranks.cell_vanish (h : Ranks d r n) (k : Nat) (cb : c < b) :
    cell k d b c = 0 := by
  apply zero_all
  intro H
  apply ite_eq_right
  intro hH
  have he := sz_mono (d:=d) (Flags.flag h.four hH.1)
  rw [hH.2.2.1,hH.2.2.2] at he
  exact Nat.not_le_of_lt cb ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp he)


def bump (k n i : Nat) := 2^((i+k)*(n-i))

theorem cell_exponent (k : Nat) (bc : b ≤ c) (cr : c ≤ r) (n : Nat) :
    2^(b*(n-b)) * 2^((c-b)*((r-b)-(c-b))) * 2^(b*(r-c) + k*((n-b)+(r-c))) =
    bump k n b * bump k r c := by
  unfold bump
  rw [show r-b-(c-b)=r-c by omega,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  have hx := congrArg (fun t => t*(r-c)) (Nat.sub_add_cancel bc)
  rw [Nat.add_mul] at hx
  congr 1
  grind

theorem Ranks.cell_estimate (h : Ranks d r n) (k : Nat)
    (bn : b ≤ n) (bc : b ≤ c) (cr : c ≤ r) :
    bump k n b * bump k r c ≤ cell k d b c ∧
    cell k d b c ≤ 16 * bump k n b * bump k r c := by
  rw [h.cell_value k bn bc cr,Nat.mul_assoc 16,← cell_exponent k bc cr n]
  have hh := Nat.sub_le_sub_right cr b
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (lower_gauss bn) (lower_gauss hh))
  · have hh' := Nat.mul_le_mul (upper_gauss bn) (upper_gauss hh)
    have he (x y z : Nat) : 16 * (x*y*z) = (4*x)*(4*y)*z := by grind
    rw [he]
    exact Nat.mul_le_mul_right _ hh'

theorem bump_sum (k n : Nat) (hk : k ≤ 1) :
    totalTo (bump k n) n ≤ 4*2^center (n+k) := by
  have hc := arc_bound (n+k)
  rcases (show k=0 ∨ k=1 by omega) with he|he
  · subst k
    have h : bump 0 n = arc n := rfl
    rw [h]
    simp only [Nat.add_zero] at hc ⊢
    omega
  · subst k
    rw [total_head] at hc
    have h : bump 1 n = fun i => arc (n+1) (i+1) := by
      funext i
      unfold bump arc
      rw [Nat.add_sub_add_right]
    rw [h]
    omega

theorem bump_peak (k n : Nat) (hk : k ≤ 1) :
    bump k n (n/2) = 2^center (n+k) := by
  unfold bump
  rcases (show k=0 ∨ k=1 by omega) with he|he
  · subst k
    rw [Nat.add_zero,Nat.add_zero,center_peak]
  · subst k
    rw [center_step,center_peak,Nat.add_mul,Nat.one_mul,show n-n/2=(n+1)/2 by omega]

theorem Ranks.mass_bounds (h : Ranks d r n) (k : Nat) (hk : k ≤ 1) :
    2^(center (n+k) + center (r+k)) ≤ mass k d ∧
    mass k d ≤ 256 * 2^(center (n+k) + center (r+k)) := by
  rw [h.partition k, Nat.pow_add]
  constructor
  · have hp := (h.cell_estimate k (Nat.div_le_self n 2)
      (Nat.div_le_div_right h.le (c:=2)) (Nat.div_le_self r 2)).1
    rw [bump_peak k n hk, bump_peak k r hk] at hp
    exact Nat.le_trans hp (Nat.le_trans (total_term (cell k d (n/2)) (Nat.div_le_self r 2))
      (total_term (fun b => totalTo (cell k d b) r) (Nat.div_le_self n 2)))
  · have hs : ∀ b, b ≤ n → totalTo (cell k d b) r ≤
        (16 * totalTo (bump k r) r) * bump k n b := by
      intro b bn
      rw [Nat.mul_right_comm,← total_mul]
      apply total_le
      intro c cr
      by_cases bc : b ≤ c
      · exact (h.cell_estimate k bn bc cr).2
      · rw [h.cell_vanish k (by omega)]
        exact Nat.zero_le _
    apply Nat.le_trans (total_le hs)
    rw [total_mul]
    have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (bump_sum k r hk)) (bump_sum k n hk)
    apply Nat.le_trans hu
    exact Nat.le_of_eq (by grind)


theorem restrict_sum {X : Type} (d : Domain X) (p : X → Prop) (f : X → Nat) :
    d.sum (fun x => if p x then f x else 0) =
    (Types.restrict d p).sum (fun x => f x.val) := by
  let s := Types.restrict d p
  rw [s.split d Subtype.val]
  apply d.congr
  intro x
  by_cases hx : p x
  · rw [ite_eq_left hx]
    refine Eq.trans (s.single ⟨x,hx⟩ (fun y => f y.val)).symm ?_
    apply s.congr
    intro y
    by_cases he : x=y.val
    · simp [he]
    · simp [he,Ne.symm he,Subtype.ext_iff]
  · rw [ite_eq_right hx]
    symm
    apply zero_all
    intro y
    apply ite_eq_right
    rintro rfl
    exact hx y.property

theorem internal_mass (d : Domain A) : mass 0 d = (allInternal d).card := by
  rw [mass,restrict_sum]
  change (points d).sum _ = _
  have hc := card_of_bij (allInternal d) (points d) Subtype.val
    (by intro x y h; exact Subtype.ext h) (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  rw [hc]
  apply Domain.congr
  intro x
  exact Nat.pow_zero _

theorem external_mass (d : Domain A) : mass 1 d = Presentation.E (model d) := by
  rw [mass,restrict_sum,Presentation.E,← Model.external_count]
  apply (points d).congr
  intro x
  rw [Nat.pow_one]
  change d.card / size d x = _
  rw [← space_size d x]
  exact (index_tag d x).symm

theorem exp_four_iff : ExpFour A ↔ ∀ x : A, W (x+x) := by
  unfold ExpFour W
  have e (x : A) : (4 : Nat) • x = x+x+(x+x) := by
    rw [show (4:Nat)=2+2 from rfl,NatModule.add_nsmul,twice]
  simp only [e]

variable {z : A}

theorem range_image (p : Projection z B) :
    (fun y => ∃ x, rangeTwo x ∧ p.map x = y) = rangeTwo := by
  funext y
  apply propext
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,rfl⟩
    exact ⟨p.map x,trivial,(p.plus _ _).symm⟩
  · rintro ⟨y,_,rfl⟩
    obtain ⟨x,rfl⟩ := p.surj y
    exact ⟨x+x,⟨x,trivial,rfl⟩,p.plus _ _⟩

theorem range_small (d : Domain A) (e : Domain B) (p : Projection z B)
    (hz : z=0 ∨ ¬ rangeTwo z) :
    sz d rangeTwo = sz e rangeTwo := by
  rw [← range_image p]
  apply sz_inj
  intro x y hx hy he
  have hk := p.kernel (x-y)
  rw [p.map_minus,he,show p.map y-p.map y=0 by grind] at hk
  rcases hk.mp rfl with hm|hm
  · grind
  rcases hz with h|h
  · grind
  have hxy := range_base.plus hx (range_base.neg hy)
  rw [← AddCommGroup.sub_eq_add_neg,hm] at hxy
  exact (h hxy).elim

theorem range_large (d : Domain A) (e : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz' : rangeTwo z) :
    sz d rangeTwo = 2 * sz e rangeTwo := by
  rw [← pre_card d e p hz]
  congr 1
  funext x
  change rangeTwo x = rangeTwo (p.map x)
  rw [← range_image p]
  apply propext
  constructor
  · exact fun h => ⟨x,h,rfl⟩
  · rintro ⟨y,hy,he⟩
    have hk := p.kernel (x-y)
    rw [p.map_minus,he,show p.map x-p.map x=0 by grind] at hk
    rcases hk.mp rfl with hm|hm
    · rwa [show x=y by grind]
    · rw [show x=y+z by grind]
      exact range_base.plus hy hz'

theorem quotient_ranks (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) : Ranks e (n+m) n := by
  obtain ⟨hw,he⟩ := type_sizes e hb
  have ht : sz e W = tor e 2 := by
    unfold tor size
    congr 1
    funext x
    change W x = ((2:Nat) • x=0)
    rw [twice];rfl
  refine ⟨?_,ht.trans hw,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := p.surj x
    unfold W
    rw [← p.plus,← p.plus,(exp_four_iff.mp h y : y+y+(y+y)=0),p.map_zero]
  · rw [soc_range,ht,Nat.mul_comm] at he
    exact Nat.eq_of_mul_eq_mul_right (size_pos _ _) he


def baseFirst (z : A) (r : Nat) :=
  if z=0 then r else if rangeTwo z then r else r+1

def baseSecond (z : A) (n : Nat) :=
  if z=0 then n else if rangeTwo z then n+1 else n

/-- Exact ranks in all three square positions, obtained from the projection. -/
theorem base_ranks (d : Domain A) {e : Domain B} (p : Projection z B)
    (h : ExpFour A) (he : Ranks e r n) :
    Ranks d (baseFirst z r) (baseSecond z n) := by
  have hh := (kernel_size d e p).1
  have h2 : sz d rangeTwo = 2^(baseSecond z n) := by
    by_cases hz : z=0
    · rw [baseSecond,ite_eq_left hz,range_small d e p (.inl hz),he.second]
    rw [baseSecond,ite_eq_right hz]
    by_cases hu : rangeTwo z
    · rw [ite_eq_left hu,range_large d e p hz hu,he.second,Nat.pow_succ,Nat.mul_comm]
    · rw [ite_eq_right hu,range_small d e p (.inr hu),he.second]
  refine ⟨exp_four_iff.mp h,?_,h2⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (baseSecond z n))
  rw [← h2,← soc_range d,hh,he.card,h2,← Nat.pow_add]
  by_cases hz : z=0
  · simp [hz,baseFirst,baseSecond]
  rw [ite_eq_right hz,Nat.mul_comm,← Nat.pow_succ]
  by_cases hu : rangeTwo z <;> simp only [baseFirst,baseSecond,ite_eq_right hz,hu,
    ite_true,ite_false] <;> congr 1 <;> omega

theorem center_gap (z : A) (nr : n ≤ r) :
    center (baseSecond z n) + center (baseFirst z r) + n/2 ≤
      center (n+1) + center (r+1) := by
  by_cases hz : z=0
  · rw [baseSecond,baseFirst,ite_eq_left hz,ite_eq_left hz,center_step n,center_step r]
    omega
  by_cases hu : rangeTwo z <;> simp only [baseFirst,baseSecond,ite_eq_right hz,hu,
    ite_true,ite_false,center_step] <;> omega

def scale (n r : Nat) := 2^(center n + center r)

theorem internal_bounds (d : Domain A) (h : Ranks d r n) :
    scale n r ≤ (allInternal d).card ∧ (allInternal d).card ≤ 256 * scale n r := by
  simpa only [internal_mass,Nat.add_zero,scale] using h.mass_bounds 0 (by decide)

theorem external_bounds (d : Domain A) (h : Ranks d r n) :
    scale (n+1) (r+1) ≤ Presentation.E (model d) ∧
    Presentation.E (model d) ≤ 256 * scale (n+1) (r+1) := by
  simpa only [external_mass,scale] using h.mass_bounds 1 (by decide)

/-- The integer bound includes ranks zero and one. -/
theorem internal_decay (d : Domain A) (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) :
    (allInternal d).card * 2^(n/2) ≤ 256 * Presentation.E (model e) := by
  have he := quotient_ranks e p h hb
  have hi := base_ranks d p h he
  have hc := Nat.mul_le_mul_right (2^(n/2)) (internal_bounds d hi).2
  unfold scale at hc
  rw [Nat.mul_assoc,← Nat.pow_add] at hc
  apply Nat.le_trans hc
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (center_gap z he.le))
    (external_bounds e he).1


theorem outside_pairs_le (e : Domain B) (p : Projection z B) :
    pairs z ((presentation e).outside p) ≤ Presentation.E (model e) ^ 2 := by
  let F := (presentation e).outside p
  let E := Presentation.E (model e)
  have hm {u v : (A × Bool → Prop) → Nat} (h : ∀ K, u K ≤ v K) :
      F u ≤ F v := by
    apply mono
    intro x
    apply mono
    intro y
    exact h _
  have hc := (presentation e).outside_linear p
  change F (fun H => F (indicator z H)) ≤ E^2
  rw [Nat.pow_two,← hc.const E]
  apply hm
  intro H
  have he : F (fun _ => 1) = E := by unfold F E; rw [hc.const,Nat.mul_one]
  rw [← he]
  apply hm
  intro K
  unfold indicator
  split <;> decide

theorem pair_decay {a e t : Nat} (h : a*t ≤ 256*e) :
    (a^2+2*a*e)*t ≤ 512*(a+e)^2 := by
  have h1 := Nat.mul_le_mul_right (a+2*e) h
  have h2 := Nat.mul_le_mul (show e ≤ a+e by omega) (show a+2*e ≤ 2*(a+e) by omega)
  have h3 := Nat.mul_le_mul_left 256 h2
  rw [show (a^2+2*a*e)*t = a*t*(a+2*e) by grind]
  apply Nat.le_trans h1
  rw [Nat.mul_assoc]
  apply Nat.le_trans h3
  exact Nat.le_of_eq (by grind)

theorem probability_decay {t c s : Nat} (hs : 0 < s) (h : c*t ≤ 512*s) :
    (t:Rat) * ((c:Rat)/s) ≤ 512 := by
  have hs' := Rat.natCast_pos.mpr hs
  have he := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at he
  apply Rat.le_of_mul_le_mul_right _ hs'
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.mul_comm]
  exact he

theorem pair_estimate {c p s r : Nat} (hr : 0<r) (hs : s=c+r) (hp : p ≤ r) :
    (p:Rat)/r ≤ ((c+p:Nat):Rat)/s ∧
    ((c+p:Nat):Rat)/s - (p:Rat)/r ≤ (c:Rat)/s := by
  have hs' := Rat.natCast_pos.mpr (show 0<s by omega)
  have hr' := Rat.natCast_pos.mpr hr
  have h1 : (p:Rat)/r ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hr'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hr'),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr hp
  have h2 : 0 ≤ (p:Rat)/r := by
    apply Rat.le_of_mul_le_mul_right _ hr'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hr'),Rat.zero_mul]
    exact Rat.natCast_nonneg
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a:=c))
  have h4 := Rat.mul_nonneg h2 (Rat.natCast_nonneg (a:=c))
  have he1 : (p:Rat)/r * s = (p:Rat)/r * c + (p:Rat) := by
    rw [hs,Rat.natCast_add,Rat.mul_add,Rat.div_mul_cancel (Rat.ne_of_gt hr')]
  have he2 : ((c+p:Nat):Rat)/s * s = (c:Rat)+p := by
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.natCast_add]
  have hm (x y z : Rat) : (x-y)*z = x*z-y*z := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hs'
  · rw [he1,he2]
    rw [Rat.one_mul] at h3
    exact Rat.add_le_add_right.mpr h3
  · rw [hm,he1,he2,Rat.div_mul_cancel (Rat.ne_of_gt hs')]
    grind


def pairProbability (z : A) (F : Family A) : Rat :=
  (pairs z F : Rat) / ((F (fun _ => 1) ^ 2 : Nat) : Rat)

/-- Exact fraction of ordered pairs with at least one internal subgroup. -/
def internalFraction (d : Domain A) (e : Domain B) : Rat :=
  let a := (allInternal d).card
  let E := Presentation.E (model e)
  ((a^2+2*a*E : Nat) : Rat) / (((a+E)^2 : Nat) : Rat)

theorem external_pos (e : Domain B) (he : Ranks e r n) : 0 < Presentation.E (model e) :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (external_bounds e he).1

theorem internal_probability (d : Domain A) (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) :
    (2:Rat)^(n/2) * internalFraction d e ≤ 512 := by
  have he := external_pos e (quotient_ranks e p h hb)
  have hs : 0 < ((allInternal d).card + Presentation.E (model e))^2 :=
    Nat.pow_pos (by omega)
  have hc := probability_decay hs (pair_decay (internal_decay d e p h hb))
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at hc
  exact hc

theorem outside_to_all (d : Domain A) (e : Domain B) (p : Projection z B)
    (h : ExpFour A) (hb : OfType B n m) :
    let O := (presentation e).outside p
    let F := combined (inside (allInternal d)) O
    pairProbability z O ≤ pairProbability z F ∧
    pairProbability z F - pairProbability z O ≤ internalFraction d e ∧
    (2:Rat)^(n/2) * (pairProbability z F - pairProbability z O) ≤ 512 := by
  intro O F
  have he := external_pos e (quotient_ranks e p h hb)
  have ht : pairProbability z O ≤ pairProbability z F ∧
      pairProbability z F - pairProbability z O ≤ internalFraction d e := by
    unfold F O pairProbability internalFraction
    have hl := (presentation e).outside_linear p
    rw [total_count _ hl,hl.const,Nat.mul_one,pair_count _ z hl]
    exact pair_estimate (Nat.pow_pos he) (by grind) (outside_pairs_le e p)
  refine ⟨ht.1,ht.2,?_⟩
  have hn : 0 ≤ (2:Rat)^(n/2) := by
    rw [show (2:Rat) = ↑(2:Nat) by rfl,← Rat.natCast_pow]
    exact Rat.natCast_nonneg
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht.2 hn)
    (internal_probability d e p h hb)

end
end Dicyclic.InternalBounds

end
section -- Cover

/-! Free exponent-four cover of the quotient. All group maps and all
coset spaces here use the same additive groups as the subgroup count. -/

namespace Dicyclic.Cover

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A B C : Type} [IntModule A] [IntModule B] [IntModule C] {z : A}
variable {r n m i b c : Nat}

abbrev Free (r : Nat) := Fin r → Fin 4

def freeDomain (r : Nat) := vectors (finDom 4) r

theorem free_four (x : Free r) : W (x+x) := by
  funext i
  exact (by decide : ∀ a : Fin 4, a+a+(a+a)=0) (x i)

theorem free_onto (x : Free r) (hx : W x) : ∃ y, y+y=x := by
  have h (i : Fin r) : ∃ a : Fin 4, a+a=x i :=
    (by decide : ∀ u : Fin 4, u+u=0 → ∃ a, a+a=u) _ (congrFun hx i)
  exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

theorem free_W (D : Domain (Free r)) : sz D W = 2^r := by
  have h := (vectors_card (finDom 4) r).2
  rw [tor_cyclic (by decide : 2 ∣ 4)] at h
  refine Eq.trans ?_ h
  let E := freeDomain r
  have h₁ : sz D W = sz E W := by
    apply match_sel D E (fun x y => W x ∧ x=y)
    · rintro a _ ⟨ha,rfl⟩
      exact ⟨ha,ha⟩
    · exact fun x hx => ⟨x,fun _ => and_iff_right hx⟩
    · intro y hy
      refine ⟨y,fun x => ⟨fun h => h.2.symm,?_⟩⟩
      rintro rfl
      exact ⟨hy,rfl⟩
  rw [h₁]
  change sz E W = sz E (fun x => (2:Nat) • x=0)
  simp only [twice]
  rfl

theorem free_card (D : Domain (Free r)) : D.card = 2^(r+r) := by
  rw [cardinal_square D free_four free_onto,free_W,Nat.pow_add]

def residue (a : Fin 4) := Fin.ofNat 2 a.val

def reduce (n m : Nat) (v : Free (n+m)) : Coordinates n m :=
  (fun i => v (i.castAdd m), fun j => residue (v (j.natAdd n)))

theorem reduce_onto (n m : Nat) : Function.Surjective (reduce n m) := by
  rintro ⟨u,v⟩
  refine ⟨Fin.addCases u (fun j => Fin.ofNat 4 (v j).val),Prod.ext ?_ ?_⟩
  · funext i
    simp [reduce]
  · funext j
    simp only [reduce,Fin.addCases_right]
    exact (by decide : ∀ a : Fin 2, residue (Fin.ofNat 4 a.val) = a) _

theorem reduce_add (x y : Free (n+m)) : reduce n m (x+y) = reduce n m x+reduce n m y := by
  refine Prod.ext rfl ?_
  funext j
  exact (by decide : ∀ a b : Fin 4, residue (a+b) = residue a + residue b)
    (x (j.natAdd n)) (y (j.natAdd n))

structure Onto (A B : Type) [IntModule A] [IntModule B] where
  map : A → B
  adds : ∀ a b, map (a+b) = map a + map b
  surj : Function.Surjective map

namespace Onto
variable (q : Onto A B)

theorem zero : q.map 0 = 0 := by
  have h := q.adds 0 0
  rw [AddCommMonoid.zero_add] at h
  grind

theorem neg (x : A) : q.map (-x) = -q.map x := by
  have he := q.adds (-x) x
  rw [AddCommGroup.neg_add_cancel,q.zero] at he
  grind

theorem sub (x y : A) : q.map (x-y) = q.map x - q.map y := by
  rw [AddCommGroup.sub_eq_add_neg,q.adds,q.neg,AddCommGroup.sub_eq_add_neg]

def andThen (p : Onto B C) : Onto A C where
  map x := p.map (q.map x)
  adds x y := by rw [q.adds,p.adds]
  surj c := by
    obtain ⟨b,rfl⟩ := p.surj c
    obtain ⟨a,rfl⟩ := q.surj b
    exact ⟨a,rfl⟩

def kernel : Point A :=
  ⟨fun x => q.map x = 0,⟨q.zero,by
    intro a b ha hb
    rw [q.adds,ha,hb,AddCommMonoid.zero_add],by
    intro a ha
    rw [q.neg,ha,AddCommGroup.neg_zero]⟩⟩

def pull (s : Point B) : Point A :=
  ⟨fun a => s.val (q.map a),⟨by rw [q.zero]; exact s.property.zero,by
    intro a b ha hb
    rw [q.adds]
    exact s.property.plus ha hb,by
    intro a ha
    rw [q.neg]
    exact s.property.neg ha⟩⟩

def push (s : Point A) : Point B :=
  ⟨fun b => ∃ a, s.val a ∧ q.map a = b,⟨⟨0,s.property.zero,q.zero⟩,by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,s.property.plus ha hb,q.adds ..⟩,by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,s.property.neg ha,q.neg _⟩⟩⟩

def over (s : Point A) := ∀ a, q.kernel.val a → s.val a

theorem pull_over (s : Point B) : q.over (q.pull s) := by
  intro a ha
  change s.val (q.map a)
  rw [show q.map a = 0 from ha]
  exact s.property.zero

theorem push_pull (s : Point B) : q.push (q.pull s) = s := by
  apply Subtype.ext
  funext b
  obtain ⟨a,rfl⟩ := q.surj b
  apply propext
  constructor
  · rintro ⟨x,hx,e⟩
    rw [← e]
    exact hx
  · exact fun h => ⟨a,h,rfl⟩

theorem pull_push {s : Point A} (hs : q.over s) : q.pull (q.push s) = s := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨x,hx,e⟩
    have hk : q.kernel.val (a-x) := by
      change q.map (a-x) = 0
      rw [q.sub,e,AddCommGroup.sub_self]
    have h := s.property.plus (hs _ hk) hx
    rwa [AddCommGroup.sub_add_cancel] at h
  · exact fun ha => ⟨a,ha,rfl⟩

theorem pull_inj : Function.Injective q.pull := by
  intro s t h
  rw [← q.push_pull s,← q.push_pull t,h]

theorem pull_sum (s t : Point B) (a : A) :
    SumMem (q.pull s).val (q.pull t).val a ↔ SumMem s.val t.val (q.map a) := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,hx,hy,(q.adds x y).symm⟩
  · rintro ⟨b,c,hb,hc,e⟩
    obtain ⟨x,rfl⟩ := q.surj b
    refine ⟨x,a-x,hb,?_,by grind⟩
    change t.val (q.map (a-x))
    rw [q.sub,← e,show q.map x+c-q.map x=c by grind]
    exact hc

theorem pull_join (s t : Point B) :
    Types.join (q.pull s) (q.pull t) = q.pull (Types.join s t) :=
  Subtype.ext (funext fun a => propext (q.pull_sum s t a))

def cosets (s : Point B) : Space (q.pull s) → Space s :=
  Quotient.lift (s := (q.pull s).property.congruence) (fun x => s.property.coset (q.map x))
    (by
      intro x y h
      apply (s.property.coset_eq_iff _ _).mpr
      rw [← q.sub]
      exact h)

theorem cosets_inj (s : Point B) : Function.Injective (q.cosets s) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro a b
  change s.property.coset (q.map a) = s.property.coset (q.map b) →
    (q.pull s).property.coset a = (q.pull s).property.coset b
  rw [s.property.coset_eq_iff,(q.pull s).property.coset_eq_iff,← q.sub]
  exact id

theorem cosets_onto (s : Point B) : Function.Surjective (q.cosets s) := by
  intro u
  refine Quotient.inductionOn u ?_
  intro b
  obtain ⟨a,rfl⟩ := q.surj b
  exact ⟨(q.pull s).property.coset a,rfl⟩

theorem index_eq (D : Domain A) (E : Domain B) (s : Point B) :
    (spaces D (q.pull s)).card = (spaces E s).card :=
  card_of_bij _ _ _ (q.cosets_inj _) (q.cosets_onto _)

theorem kernel_size (D : Domain A) (E : Domain B) :
    D.card = size D q.kernel * E.card := by
  have h := D.uniform E q.map q.adds q.surj (ind (fun b => b=0))
  change size D q.kernel * E.card = D.card * sz E (fun b => b=0) at h
  rw [sz_one,Nat.mul_one] at h
  exact h.symm

end Onto


def squareMap (p : Projection z B) : Onto A B := ⟨p.map,p.plus,p.surj⟩

theorem square_over (p : Projection z B) (s : Point A) :
    (squareMap p).over s ↔ s.val z := by
  constructor
  · exact fun h => h _ p.map_z
  · intro hs a ha
    rcases (p.kernel a).mp ha with rfl|rfl
    · exact s.property.zero
    · exact hs

def naturalCover (n m : Nat) : Onto (Free (n+m)) (Coordinates n m) :=
  ⟨reduce n m,reduce_add,reduce_onto n m⟩

def E0 (n m : Nat) := (naturalCover n m).kernel

theorem kernel_coordinates (x : Free (n+m)) :
    (E0 n m).val x ↔
      (∀ i : Fin n, x (i.castAdd m)=0) ∧ (∀ j : Fin m, residue (x (j.natAdd n))=0) := by
  change reduce n m x = (0,0)
    ↔ (∀ i : Fin n, x (i.castAdd m)=0) ∧ (∀ j : Fin m, residue (x (j.natAdd n))=0)
  rw [reduce,Prod.mk.injEq,funext_iff,funext_iff]
  rfl

theorem kernel_in_W (x : Free (n+m)) (hx : (E0 n m).val x) : W x := by
  obtain ⟨ha,hb⟩ := (kernel_coordinates x).mp hx
  funext i
  change x i + x i = 0
  cases i using Fin.addCases with
  | left i => rw [ha i,AddCommMonoid.zero_add]
  | right j => exact (by decide : ∀ a : Fin 4, residue a = 0 → a+a = 0) _ (hb j)

def projection (h : OfType B n m) : Onto (Free (n+m)) B :=
  (naturalCover n m).andThen ⟨h.choose,h.choose_spec.2.2,h.choose_spec.2.1⟩

theorem kernel (h : OfType B n m) : (projection h).kernel = E0 n m := by
  let q : Onto (Coordinates n m) B := ⟨h.choose,h.choose_spec.2.2,h.choose_spec.2.1⟩
  apply Subtype.ext
  funext x
  change (q.map (reduce n m x) = 0) = (reduce n m x = 0)
  exact propext ⟨fun e => h.choose_spec.1 (e.trans q.zero.symm),
    fun e => (congrArg q.map e).trans q.zero⟩

theorem kernel_dim (D : Domain (Free (n+m))) :
    size D (E0 n m) = 2^m := by
  let M := prodDomain (vectors (finDom 4) n) (vectors (finDom 2) m)
  have ht : OfType (Coordinates n m) n m := ⟨id,fun _ _ e => e,fun x => ⟨x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨hw,hc⟩ := type_sizes M ht
  have he := (naturalCover n m).kernel_size D M
  rw [free_card,hc,hw] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos (n+m)))
  rw [← Nat.pow_add, ← Nat.pow_add,show m+(n+(n+m))=n+m+(n+m) by omega]
  rw [Nat.pow_add 2 n (n+m)]
  exact he.symm

theorem lifted_over (h : OfType B n m) (s : Point (Free (n+m))) :
    (projection h).over s ↔ ∀ x, (E0 n m).val x → s.val x := by
  rw [Onto.over,kernel]

def toFree (p : Projection z B) (h : OfType B n m) (s : Point A) :=
  (projection h).pull ((squareMap p).push s)

def toBase (p : Projection z B) (h : OfType B n m) (s : Point (Free (n+m))) :=
  (squareMap p).pull ((projection h).push s)

theorem original_lift (p : Projection z B) (h : OfType B n m) (s : Point A) (hs : s.val z) :
    (∀ x, (E0 n m).val x → (toFree p h s).val x) ∧ toBase p h (toFree p h s) = s := by
  refine ⟨(lifted_over h _).mp ((projection h).pull_over _),?_⟩
  rw [toBase,toFree,Onto.push_pull,Onto.pull_push _ ((square_over p _).mpr hs)]

theorem lift_original (p : Projection z B) (h : OfType B n m) (s : Point (Free (n+m)))
    (hs : ∀ x, (E0 n m).val x → s.val x) :
    (toBase p h s).val z ∧ toFree p h (toBase p h s) = s := by
  refine ⟨(square_over p _).mp ((squareMap p).pull_over _),?_⟩
  rw [toFree,toBase,Onto.push_pull,Onto.pull_push _ ((lifted_over h _).mpr hs)]

theorem index_preserved (p : Projection z B) (h : OfType B n m)
    (D : Domain A) (E : Domain B) (F : Domain (Free (n+m))) (s : Point A) (hs : s.val z) :
    (spaces D s).card = (spaces F (toFree p h s)).card := by
  have he := (squareMap p).index_eq D E ((squareMap p).push s)
  rw [Onto.pull_push _ ((square_over p _).mpr hs)] at he
  rw [toFree,Onto.index_eq _ F E]
  exact he

theorem outer_test (p : Projection z B) (h : OfType B n m) (s t : Point A)
    (hs : s.val z) (ht : t.val z) (a b : A) (x y : Free (n+m))
    (ha : (projection h).map x = p.map a) (hb : (projection h).map y = p.map b) :
    Permutes z (outer s.val a) (outer t.val b) ↔
    SumMem (toFree p h s).val (toFree p h t).val ((x-y)+(x-y)) := by
  have he := (squareMap p).pull_sum ((squareMap p).push s) ((squareMap p).push t)
    ((a-b)+(a-b))
  rw [Onto.pull_push _ ((square_over p _).mpr hs),Onto.pull_push _ ((square_over p _).mpr ht)] at he
  rw [outer_permutes_iff s.property t.property hs,he,toFree,toFree,Onto.pull_sum,Onto.adds,
    Onto.sub,Onto.adds,Onto.sub,ha,hb]
  rfl

theorem label_test (p : Projection z B) (h : OfType B n m) (s t : Point B)
    (x y : Free (n+m)) :
    Permutes z (p.label s.val ((projection h).map x)) (p.label t.val ((projection h).map y)) ↔
      SumMem ((projection h).pull s).val ((projection h).pull t).val ((x-y)+(x-y)) := by
  rw [p.label_permutes_iff s.property t.property,Onto.pull_sum,Onto.adds,Onto.sub]


def liftedBase (p : Projection z B) (h : OfType B n m) (H : A × Bool → Prop) (x : Free (n+m)) :=
  p.image (trace H) ((projection h).map x)

theorem liftedBase_ext (p : Projection z B) (h : OfType B n m) (s : Point B) (q : Space s) :
    liftedBase p h (p.extLabel s.property q) = ((projection h).pull s).val := by
  refine Quotient.inductionOn q ?_
  intro a
  change (fun x => p.image (p.pre s.val) ((projection h).map x)) = _
  rw [p.image_pre]
  rfl

def allowed (K : Point A) (H : A → Prop) := Base H ∧ ∀ a, K.val a → H a

theorem reindex (q : Onto A B) (D : Domain A) (E : Domain B) (f : (A → Prop) → Nat) :
    (points E).sum (fun s => (spaces E s).card * f (q.pull s).val) =
      (predicates D).sum (fun H => if allowed q.kernel H then D.card / sz D H * f H else 0) := by
  rw [(points E).split (predicates D) (fun s => (q.pull s).val)]
  apply (predicates D).congr
  intro H
  by_cases ha : allowed q.kernel H
  · let T : Point A := ⟨H,ha.1⟩
    let s := q.push T
    have he : q.pull s = T := q.pull_push ha.2
    have hu (t : Point B) : (q.pull t).val = H ↔ s=t :=
      ⟨fun h => q.pull_inj (he.trans (Subtype.ext h.symm)),fun h => h ▸ congrArg Subtype.val he⟩
    have hsingle := (points E).single s
      (fun t => (spaces E t).card * f (q.pull t).val)
    simp only [hu,hsingle,ha,ite_true]
    rw [← q.index_eq D E s,he,space_size]
    rfl
  · rw [ite_eq_right ha]
    apply zero_all
    intro t
    apply ite_eq_right
    intro he
    exact ha (he ▸ (show allowed q.kernel (q.pull t).val from
      ⟨(q.pull t).property,q.pull_over t⟩))

/-- External subgroups select lifted subgroups containing E₀ with
multiplicity equal to their index. The identity holds for every statistic. -/
theorem external_cover (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → Nat) :
    (presentation E).outside p (fun H => f (liftedBase p h H)) =
      (predicates F).sum (fun H =>
        if allowed (E0 n m) H then F.card / sz F H * f H else 0) := by
  have hr := reindex (projection h) F E f
  rw [kernel] at hr
  refine Eq.trans ?_ hr
  apply (points E).congr
  intro s
  change (spaces E s).sum (fun q => f (liftedBase p h (p.extLabel s.property q))) = _
  simp only [liftedBase_ext,(spaces E s).const]

theorem external_weight (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ n+m) :
    (presentation E).outside p
      (fun H => if classAt F (E0 n m).val b c (liftedBase p h H) then 1 else 0) =
      gauss (n+m-m) (c-m) * gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c) := by
  refine Eq.trans (external_cover p h F E
    (fun H => if classAt F (E0 n m).val b c H then 1 else 0)) ?_
  rw [← flag_weight F (E0 n m).property kernel_in_W free_four free_onto
    (kernel_dim F) (free_W F) bc mc cr]
  apply (predicates F).congr
  intro H
  by_cases hc : classAt F (E0 n m).val b c H
  · simp [hc,show allowed (E0 n m) H from ⟨hc.1,hc.2.1⟩]
  · simp [hc]


def quotient (s : Point B) : Onto B (Space s) :=
  ⟨s.property.coset,fun _ _ => rfl, fun q => Quotient.exists_rep q⟩

theorem doubles_image (q : Onto (Free r) B) (x : B) :
    rangeTwo x ↔ ∃ a, W a ∧ q.map a = x := by
  constructor
  · rintro ⟨y,_,rfl⟩
    obtain ⟨z,rfl⟩ := q.surj y
    exact ⟨z+z,free_four z,q.adds _ _⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,rfl⟩ := free_onto a ha
    exact ⟨q.map b,trivial,(q.adds _ _).symm⟩

theorem double_size (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) :
    sz F W = sz F (soc q.kernel.val) * sz E rangeTwo := by
  apply uniform_fibers F E q.map _ _ _
    (fun a ha => (doubles_image q _).mpr ⟨a,ha,rfl⟩)
  intro b hb
  obtain ⟨a,ha,rfl⟩ := (doubles_image q b).mp hb
  refine Eq.trans ?_ (F.translate (ind (soc q.kernel.val)) (-a))
  apply F.congr
  intro x
  have he : W x ∧ q.map x = q.map a ↔ soc q.kernel.val (x + -a) := by
    change W x ∧ q.map x = q.map a ↔ q.map (x + -a)=0 ∧ W (x + -a)
    rw [← AddCommGroup.sub_eq_add_neg,q.sub,AddCommGroup.sub_eq_zero_iff]
    exact ⟨fun ⟨hx,eq⟩ => ⟨eq,wbase.minus hx ha⟩,fun ⟨eq,hx⟩ =>
      ⟨by simpa only [AddCommGroup.sub_add_cancel] using wbase.plus hx ha,eq⟩⟩
  simp only [ind,he]

theorem double_quotient (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) (s : Point B) :
    sz F (soc (q.pull s).val) * sz (spaces E s) rangeTwo = 2^r := by
  have he : (q.andThen (quotient s)).kernel = q.pull s := by
    apply Subtype.ext
    funext a
    exact propext (zero_iff s (q.map a))
  have h := double_size (q.andThen (quotient s)) F (spaces E s)
  rw [free_W,he] at h
  exact h.symm

/-- The statistic log₂ |2(B/(S+T))|, before passing to the cover. -/
def defect (E : Domain B) (s t : Point B) :=
  Nat.log2 (sz (spaces E (Types.join s t)) rangeTwo)

def codim (F : Domain (Free r)) (U V : Free r → Prop) :=
  r - Nat.log2 (sz F (soc (SumMem U V)))

theorem double_power (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B)
    (s t : Point B) :
    sz (spaces E (Types.join s t)) rangeTwo =
      2^(codim F (q.pull s).val (q.pull t).val) := by
  let J := Types.join (q.pull s) (q.pull t)
  have h := double_quotient q F E (Types.join s t)
  rw [← q.pull_join] at h
  obtain ⟨b,hb,he⟩ := dim_exists F (soc_base J.property) wbase (fun _ hx => hx.2) (free_W F)
  change sz F (soc J.val) * sz (spaces E (Types.join s t)) rangeTwo = 2^r at h
  change sz (spaces E (Types.join s t)) rangeTwo = 2^(r - Nat.log2 (sz F (soc J.val)))
  rw [he,Nat.log2_two_pow]
  rw [he] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
    (h.trans (by rw [Nat.mul_comm,Nat.pow_sub_mul_pow 2 hb]))

theorem defect_codim (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B)
    (s t : Point B) :
    defect E s t = codim F ((projection h).pull s).val ((projection h).pull t).val := by
  rw [defect,double_power (projection h) F E,Nat.log2_two_pow]

theorem actual_codim (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (s t : Point B) (a : Space s) (b : Space t) :
    defect E s t = codim F (liftedBase p h (p.extLabel s.property a))
      (liftedBase p h (p.extLabel t.property b)) := by
  rw [liftedBase_ext,liftedBase_ext,defect_codim h F]

theorem quotient_soc (E : Domain B) (s : Point B) :
    sz (spaces E s) W = 1 + (model E).above s := by
  rw [← (presentation E).quotients.involutions]
  apply (spaces E s).congr
  intro a
  by_cases h : a+a=0 <;> simp [W,ind,Model.doubleZero,h]

def good (p : Projection z B) (E : Domain B) (s t : Point B) :=
  (spaces E s).sum (fun a => (spaces E t).sum (fun b =>
    if Permutes z (p.extLabel s.property a) (p.extLabel t.property b) then 1 else 0))

theorem good_double (p : Projection z B) (E : Domain B) (s t : Point B) :
    good p E s t * sz (spaces E (Types.join s t)) rangeTwo =
      (spaces E s).card * (spaces E t).card := by
  let J := Types.join s t
  have h := (presentation E).quotients.success_at s t
  have wt (u : Point B) : (model E).wt u = (spaces E u).card := index_tag E u
  rw [(presentation E).good p s t,wt,wt,wt] at h
  change good p E s t * (spaces E J).card =
    (spaces E s).card * (spaces E t).card * (1+(model E).above J) at h
  have hh := sz_pos (d := spaces E J) (p := W) _ wbase.zero
  rw [soc_range, ← quotient_soc, Nat.mul_comm (sz (spaces E J) W),← Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right hh h

/-- Conditional on the two base subgroups, the number of successful
coset pairs is exactly 2^(-X) times the number of ordered coset pairs. -/
theorem conditional (p : Projection z B) (h : OfType B n m)
    (E : Domain B) (s t : Point B) :
    good p E s t * 2^(defect E s t) = (spaces E s).card * (spaces E t).card := by
  have he := good_double p E s t
  rw [double_power (projection h) (freeDomain _)] at he
  rw [defect_codim h (freeDomain _)]
  exact he


def sample (F : Domain (Free (n+m))) (f : (Free (n+m) → Prop) → Nat) :=
  (predicates F).sum fun H => if allowed (E0 n m) H then F.card / sz F H * f H else 0

def moment (F : Domain (Free (n+m))) (f : Nat → Nat) :=
  sample F fun H => sample F fun K => f (codim F H K)

theorem sample_eq (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → Nat) :
    sample F f = (presentation E).outside p (fun H => f (liftedBase p h H)) :=
  (external_cover p h F E f).symm

theorem sample_total (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (w : Nat) :
    sample F (fun _ => w) = Presentation.E (model E)*w := by
  rw [sample_eq p h F E,((presentation E).outside_linear p).const]

theorem pair_sample (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B)
    (f : (Free (n+m) → Prop) → (Free (n+m) → Prop) → Nat) :
    (sample F (fun U => sample F (f U))) =
      (presentation E).outside p (fun H =>
        (presentation E).outside p (fun K => f (liftedBase p h H) (liftedBase p h K))) := by
  simp only [sample_eq p h F E]

theorem pair_law (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : Nat → Nat) :
    moment F f = (presentation E).outside p (fun H =>
      (presentation E).outside p (fun K =>
        f (codim F (liftedBase p h H) (liftedBase p h K)))) :=
  pair_sample p h F E (fun U V => f (codim F U V))

theorem moment_const (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) :
    moment F (fun _ => 1) = (Presentation.E (model E))^2 := by
  simp only [moment,sample_total p h F E,Nat.mul_one,Nat.pow_two]

theorem reorder (p : Projection z B) (E : Domain B)
    (f : (A × Bool → Prop) → (A × Bool → Prop) → Nat) :
    (presentation E).outside p (fun H => (presentation E).outside p (f H)) =
    (points E).sum (fun s => (points E).sum (fun t =>
      (spaces E s).sum (fun a => (spaces E t).sum (fun b =>
        f (p.extLabel s.property a) (p.extLabel t.property b))))) := by
  apply (points E).congr
  intro s
  exact (spaces E s).swap (points E) (fun a t =>
    (spaces E t).sum (fun b => f (p.extLabel s.property a) (p.extLabel t.property b)))

theorem moment_quotient (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) (f : Nat → Nat) :
    moment F f = (points E).sum fun s => (points E).sum fun t =>
      (spaces E s).card * (spaces E t).card * f (defect E s t) := by
  rw [pair_law p h F E,reorder]
  apply (points E).congr
  intro s
  apply (points E).congr
  intro t
  simp only [← actual_codim p h F E,Domain.const,Nat.mul_assoc]

theorem defect_bound (h : OfType B n m) (E : Domain B) (s t : Point B) :
    defect E s t ≤ n+m := by
  rw [defect_codim h (freeDomain _),codim]
  exact Nat.sub_le _ _

/-- Integer form of the identity between the outside probability and
the expectation of 2^(-X) under the two independent index weights. -/
theorem expected_success (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) :
    pairs z ((presentation E).outside p) * 2^(n+m) =
      moment F (fun x => 2^(n+m-x)) := by
  rw [pairs,reorder,← Domain.mulRight,moment_quotient p h F E]
  apply (points E).congr
  intro s
  rw [← Domain.mulRight]
  apply (points E).congr
  intro t
  change good p E s t * 2^(n+m) = _
  rw [← conditional p h E s t,Nat.mul_assoc,← Nat.pow_add,
    Nat.add_sub_of_le (defect_bound h E s t)]

theorem outside_mean (p : Projection z B) (h : OfType B n m)
    (F : Domain (Free (n+m))) (E : Domain B) :
    pairProbability z ((presentation E).outside p) =
    (moment F (fun x => 2^(n+m-x)) : Rat) /
      (((moment F (fun _ => 1))*2^(n+m) : Nat) : Rat) := by
  rw [← expected_success p h F E,moment_const p h F E,pairProbability,
    ((presentation E).outside_linear p).const,Nat.mul_one,Rat.natCast_mul,Rat.natCast_mul,
    Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos (n+m))))
  grind

end
end Dicyclic.Cover

end
section -- Intersection

/-! Intersection counts in binary spaces. Count a second subspace through a
fixed intersection by marking one vector outside that intersection. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section

theorem two_lt (n : Nat) : 0 < 2^(n+1)-1 := by
  have := Nat.pow_pos (n := n) (by decide : 0 < 2)
  rw [Nat.pow_succ]
  omega

theorem gaussian_rules (n : Nat) : ∀ k, k ≤ n →
    gauss (n+1) (k+1) * (2^(k+1)-1) = gauss n k * (2^(n+1)-1) ∧
    gauss n k * (2^(n+1)-1) = gauss (n+1) k * (2^(n+1-k)-1) := by
  induction n with
  | zero =>
    intro k h
    have : k=0 := by omega
    subst k
    simp [gauss]
  | succ n ih =>
    have first (k : Nat) (h : k ≤ n+1) :
        gauss (n+1+1) (k+1) * (2^(k+1)-1) = gauss (n+1) k * (2^(n+1+1)-1) := by
      rw [gauss,Nat.add_sub_cancel]
      apply Nat.div_mul_cancel
      by_cases e : k = n+1
      · rw [e]
        exact Nat.dvd_mul_left _ _
      obtain ⟨aux,prev⟩ := ih k (by omega)
      have id : 2^(n+1+1)-1 = 2^(n+1-k)-1 + 2^(n+1-k)*(2^(k+1)-1) := by
        rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,show n+1-k+(k+1)=n+1+1 by omega]
        have := Nat.pow_pos (n := n+1-k) (by decide : 0 < 2)
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1-k ≤ n+1+1 by omega)
        omega
      rw [id,Nat.mul_add,← prev,← aux,← Nat.mul_assoc]
      exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    intro k h
    refine ⟨first k h,?_⟩
    cases k with
    | zero => simp [gauss]
    | succ j =>
      obtain ⟨a,b⟩ := ih j (by omega)
      apply Nat.eq_of_mul_eq_mul_right (two_lt j)
      rw [Nat.mul_right_comm,a,b,Nat.mul_right_comm (gauss (n+1+1) (j+1)),first j (by omega)]
      rw [show n+1+1-(j+1)=n+1-j by omega,Nat.mul_right_comm]
variable {A : Type} [IntModule A] {S V U T : A → Prop}

def transverse (d : Domain A) (S V T : A → Prop) (r : Nat) (U : A → Prop) :=
  subs d S T r U ∧ meet U V = S

theorem shift_transverse (d : Domain A) {z : A} {r : Nat}
    (v : Base V) (sv : ∀ x, S x → V x) (hz : ¬ V z) :
    transverse d S V T r U ∧ U z ↔
    transverse d (adjoin S z) (adjoin V z) T r U := by
  constructor
  · rintro ⟨⟨⟨u,su,ut,a⟩,b⟩,uz⟩
    have ins : ∀ x, adjoin S z x → U x := by
      rintro x (h|h)
      · exact su _ h
      · have := u.plus (su _ h) uz
        rwa [show x-z+z=x by grind] at this
    refine ⟨⟨u,ins,ut,a⟩,?_⟩
    funext x
    apply propext
    constructor
    · rintro ⟨hx,hv|hv⟩
      · exact .inl (by rw [← b];exact ⟨hx,hv⟩)
      · exact .inr (by rw [← b];exact ⟨u.minus hx uz,hv⟩)
    · exact fun h => ⟨ins _ h,h.elim (fun a => .inl (sv _ a)) (fun a => .inr (sv _ a))⟩
  · rintro ⟨⟨u,su,ut,a⟩,eq⟩
    have h0 : U z := su z (by
      by_cases e : S 0
      · exact .inr (by rw [show z-z=0 by grind];exact e)
      · have e0 : adjoin S z 0 := by rw [← eq];exact ⟨u.zero,.inl v.zero⟩
        rcases e0 with h|h
        · exact False.elim (e h)
        · have aux := v.neg (sv _ h)
          rw [show -(0-z)=z by grind] at aux
          exact False.elim (hz aux))
    refine ⟨⟨⟨u,fun _ h => su _ (.inl h),ut,a⟩,?_⟩,h0⟩
    funext x
    apply propext
    constructor
    · rintro ⟨hu,hv⟩
      have h : adjoin S z x := by rw [← eq];exact ⟨hu,.inl hv⟩
      exact h.elim id (fun b => False.elim (outside v hz x hv (sv _ b)))
    · exact fun a => ⟨su _ (.inl a),sv _ a⟩

theorem transverse_count (d : Domain A) (s : Base S) (v : Base V) (t : Base T)
    (sv : ∀ x, S x → V x) (vt : ∀ x, V x → T x) (wt : ∀ x, T x → W x)
    {n e k : Nat} (kn : k ≤ n) (svs : sz d V = 2^e * sz d S)
    (stv : sz d T = 2^n * sz d V) :
    sz (predicates d) (transverse d S V T (2^k * sz d S)) = gauss n k * 2^(e*k) := by
  induction k generalizing n S V with
  | zero =>
    rw [gauss,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    refine sz_unique S ⟨⟨s,fun _ h => h,fun x h => vt _ (sv x h),rfl⟩,?_⟩
      (fun _ h => (eq_of_incl h.1.2.1 h.1.2.2.2.symm).symm)
    exact funext fun x => propext ⟨fun h => h.1,fun h => ⟨h,sv _ h⟩⟩
  | succ k ih =>
    obtain _|n := n
    · omega
    let P := transverse d S V T (2^(k+1) * sz d S)
    let F (U : A → Prop) (z : A) := P U ∧ U z ∧ ¬ S z
    have lef : (predicates d).sum (fun U => sz d (F U)) =
        sz (predicates d) P * ((2^(k+1)-1) * sz d S) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro U
      by_cases h : P U
      · have a := difference_sz d h.1.2.1
        rw [h.1.2.2.2] at a
        simpa [F,h,ind,sz,Nat.sub_mul] using a
      · have he : ind (F U) = fun _ => 0 := by funext x;simp [ind,F,h]
        simp [he,ind,h,Domain.const]
    have rig : d.sum (fun z => sz (predicates d) (fun U => F U z)) =
        sz d (fun z => T z ∧ ¬ V z) * (gauss n k * 2^(e*k)) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro z
      by_cases h : T z ∧ ¬ V z
      · have wz := wt z h.1
        have hs := adjoin_base s (z := z) (by rw [wz];exact s.zero)
        have hv := adjoin_base v (z := z) (by rw [wz];exact v.zero)
        have szs := adjoin_size d s (fun b => h.2 (sv _ b))
        have szv := adjoin_size d v h.2
        have st : ∀ x, adjoin S z x → adjoin V z x :=
          fun _ a => a.elim (fun b => .inl (sv _ b)) (fun b => .inr (sv _ b))
        have uv : ∀ x, adjoin V z x → T x := by
          rintro x (a|a)
          · exact vt _ a
          · have b := t.plus (vt _ a) h.1
            rwa [show x-z+z=x by grind] at b
        have he := ih hs hv st uv (n := n) (by omega) (by rw [szs,szv,svs,Nat.mul_left_comm])
          (by rw [stv,szv,Nat.pow_succ,Nat.mul_assoc])
        rw [szs,← Nat.mul_assoc,← Nat.pow_succ] at he
        have eq : (fun U => F U z) =
            transverse d (adjoin S z) (adjoin V z) T (2^(k+1) * sz d S) := by
          funext U
          apply propext
          rw [← shift_transverse d v sv h.2]
          exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,fun e => h.2 (sv _ e)⟩⟩
        rw [eq]
        simpa [ind,h,sz] using he
      · have he : ind (fun U => F U z) = fun _ => 0 := by
          funext U
          apply ite_eq_right
          rintro ⟨p,hz,nz⟩
          apply h
          exact ⟨p.1.2.2.1 _ hz,fun vz => nz (by rw [← p.2];exact ⟨hz,vz⟩)⟩
        simp [he,h,ind,Domain.const]
    have eq : (predicates d).sum (fun U => sz d (F U)) =
        d.sum (fun z => sz (predicates d) (fun U => F U z)) :=
      Domain.swap _ _ (fun U z => ind (F U) z)
    rw [lef,rig,difference_sz d vt,stv,svs,show 2^(n+1)*(2^e*sz d S)-2^e*sz d S =
      (2^(n+1)-1)*(2^e*sz d S) by rw [Nat.sub_mul,Nat.one_mul]] at eq
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (two_lt k) (sz_pos (d := d) _ s.zero))
    change sz (predicates d) P * _ = _
    rw [eq,Nat.mul_succ e k,Nat.pow_add 2 (e*k) e]
    have a := (gaussian_rules n k (by omega)).1
    rw [show gauss (n+1) (k+1) * (2^(e*k)*2^e) * ((2^(k+1)-1)*sz d S) =
        gauss (n+1) (k+1)*(2^(k+1)-1) * (2^(e*k)*2^e*sz d S) by ac_rfl,a]
    ac_rfl

/-- Given V of relative dimension a inside T, count the U of relative
dimension b meeting V in relative dimension h. All objects contain E. -/
theorem intersection_count (d : Domain A) {E : A → Prop} (e : Base E)
    (v : Base V) (t : Base T) (ev : ∀ x, E x → V x) (vt : ∀ x, V x → T x)
    (wt : ∀ x, T x → W x) {r a b h : Nat}
    (ha : h ≤ a) (hb : h ≤ b) (ar : a ≤ r) (br : b-h ≤ r-a)
    (sv : sz d V = 2^a * sz d E) (st : sz d T = 2^r * sz d E) :
    sz (predicates d) (fun U => subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E) =
      gauss a h * gauss (r-a) (b-h) * 2^((a-h)*(b-h)) := by
  have choices := subspace_count d e v (fun x hx => wt x (vt x hx)) ev ha sv
  rw [← choices,Nat.mul_assoc]
  let P (U : A → Prop) := subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E
  unfold sz
  rw [← Domain.mulRight]
  apply sum_fibers (f := fun U => meet U V)
  intro S
  change sz (predicates d) (fun U => P U ∧ meet U V = S) = ind (subs d E V (2^h * sz d E)) S * _
  by_cases hs : subs d E V (2^h * sz d E) S
  · rw [ind,ite_eq_left hs,Nat.one_mul]
    have a' : sz d V = 2^(a-h)*sz d S := by rw [sv,hs.2.2.2,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel ha]
    have r' : sz d T = 2^(r-a)*sz d V := by rw [st,sv,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel ar]
    have c := transverse_count d hs.1 v t hs.2.2.1 vt wt br a' r'
    rw [hs.2.2.2,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hb] at c
    refine Eq.trans ?_ c
    apply Domain.congr
    intro U
    have he : (P U ∧ meet U V = S) ↔ transverse d S V T (2^b * sz d E) U := by
      constructor
      · rintro ⟨⟨⟨u,_,ut,a⟩,_⟩,rfl⟩
        exact ⟨⟨u,fun _ h => h.1,ut,a⟩,rfl⟩
      · rintro ⟨⟨u,su,ut,a⟩,eq⟩
        exact ⟨⟨⟨u,fun x h => su x (hs.2.1 _ h),ut,a⟩,eq.symm ▸ hs.2.2.2⟩,eq⟩
    change ind (fun U => P U ∧ meet U V = S) U = _
    simp only [ind,he]
  · have hn : ind (fun U => P U ∧ meet U V = S) = fun _ => 0 := by
      funext U
      apply ite_eq_right
      rintro ⟨⟨⟨u,eu,_,_⟩,a⟩,rfl⟩
      exact hs ⟨meet_base u v,fun x h => ⟨eu _ h,ev x h⟩,fun _ h => h.2,a⟩
    change sz (predicates d) (fun U => P U ∧ meet U V = S) = _
    rw [ind,ite_eq_right hs,Nat.zero_mul]
    unfold sz
    rw [hn,Domain.const,Nat.mul_zero]
end
end Dicyclic.Flags

end
section -- RelativeFlags

/-! Finite incidence and conditional distribution identities used when
restricting the lower spaces of two flags to the forced common space. -/

namespace Dicyclic.RelativeFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A] {D D' E S U U' V : A → Prop}
variable {b b' c m r a a' h j : Nat}
variable (d : Domain A)

/-- Cardinality of a sum, with its actual intersection as a fiber. -/
theorem sum_size (u : Base U) (v : Base V) :
    sz d U * sz d V = sz d (meet U V) * sz d (SumMem U V) := by
  let P (z : A × A) := U z.1 ∧ V z.2
  let add (z : A × A) := z.1+z.2
  have he : sz (prodDomain d d) P = sz d U * sz d V := by
    unfold sz
    rw [product_sum d d, ← d.mulRight]
    apply d.congr
    intro x
    rw [← d.mulLeft]
    apply d.congr
    intro y
    by_cases hx : U x <;> by_cases hy : V y <;> simp [ind,P,hx,hy]
  rw [← he]
  apply uniform_fibers _ d add _ _ _ (fun z hz => ⟨_,_,hz.1,hz.2,rfl⟩)
  rintro _ ⟨x,y,hx,hy,rfl⟩
  symm
  let f (a : A) := (x+a,y-a)
  rw [sz_inj d (prodDomain d d) f (meet U V) (by
    intro a b _ _ e
    have h : x+a=x+b := congrArg Prod.fst e
    grind)]
  congr 1
  funext z
  apply propext
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨u.plus hx ha.1,v.minus hy ha.2⟩,by unfold f add; dsimp; grind⟩
  · rintro ⟨⟨ha,hb⟩,he⟩
    change z.1+z.2=x+y at he
    refine ⟨z.1-x,⟨u.minus ha hx,?_⟩,?_⟩
    · rw [show z.1-x=y-z.2 by grind]
      exact v.minus hy hb
    · exact Prod.ext (show x+(z.1-x)=z.1 by grind) (show y-(z.1-x)=z.2 by grind)

theorem sum_dim (u : Base U) (v : Base V) (hu : sz d U = 2^b) (hv : sz d V = 2^c)
    (hj : sz d (meet U V) = 2^j) : sz d (SumMem U V) = 2^(b+c-j) := by
  have le := sz_mono (d := d) (p := meet U V) (q := U) (fun _ ha => ha.1)
  rw [hu,hj] at le
  have lj := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
  have he := sum_size d u v
  rw [hu,hv,hj,← Nat.pow_add] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
  rw [← he,← Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem relative_count (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (mb : m ≤ b) (br : b ≤ r) :
    sz (predicates d) (subs d E S (2^b)) = gauss (r-m) (b-m) := by
  have h := subspace_count d e s ws es (Nat.sub_le_sub_right br m)
    (by rw [hm,hr, Nat.pow_sub_mul_pow _ (Nat.le_trans mb br)])
  rw [hm,Nat.pow_sub_mul_pow _ mb] at h
  exact h

theorem flags_through_iff (u : Base U) (e : Base E) (hu : sz d U = 2^b) :
    (fun V => subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U) =
      subs d (SumMem U E) S (2^c) := by
  funext V
  apply propext
  constructor
  · rintro ⟨⟨v,ev,vs,hv⟩,_,_,uv,_⟩
    exact ⟨v,(u.join_le_iff e v).mpr ⟨uv,ev⟩,vs,hv⟩
  · rintro ⟨v,t,vs,hv⟩
    obtain ⟨uv,ev⟩ := (u.join_le_iff e v).mp t
    exact ⟨⟨v,ev,vs,hv⟩,u,by rintro _ rfl; exact u.zero,uv,hu⟩

/-- At fixed D = U ∩ E the number of possible upper spaces of dimension
c depends only on the dimensions, including zero when no such V exists. -/
theorem flags_through (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ha : sz d D = 2^a) (hu : transverse d D E S (2^b) U) (cr : c ≤ r) :
    sz (predicates d) (fun V => subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U) =
      if b+m-a ≤ c then gauss (r-(b+m-a)) (c-(b+m-a)) else 0 := by
  obtain ⟨⟨u,_,us,hb⟩,he⟩ := hu
  have ht := sum_dim d u e hb hm (he ▸ ha : sz d (meet U E) = 2^a)
  rw [flags_through_iff d u e hb]
  split
  · next h =>
    exact relative_count d (u.join e) s ((u.join_le_iff e s).mpr ⟨us,es⟩) ws ht hr h cr
  · next h =>
    apply zero_all
    intro V
    apply ite_eq_right
    intro hv
    have le := sz_mono (d := d) hv.2.1
    rw [ht,hv.2.2.2] at le
    exact h ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)

/-- The conditional flag measure on U is a constant multiple of
counting measure on all b-planes meeting E exactly in D. -/
theorem conditional_uniform (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ha : sz d D = 2^a) (cr : c ≤ r) (b : Nat) (f : (A → Prop) → Nat) :
    (predicates d).sum (fun V => (predicates d).sum (fun U =>
      if subs d E S (2^c) V ∧ subs d (fun x => x=0) V (2^b) U ∧ meet U E=D
      then f U else 0)) =
    (predicates d).sum (fun U => if transverse d D E S (2^b) U then f U else 0) *
      (if b+m-a ≤ c then gauss (r-(b+m-a)) (c-(b+m-a)) else 0) := by
  rw [Domain.swap,← Domain.mulRight]
  apply (predicates d).congr
  intro U
  by_cases hu : transverse d D E S (2^b) U
  · rw [ite_eq_left hu, ← flags_through d e s es ws hm hr ha hu cr]
    unfold sz
    rw [← Domain.mulLeft]
    apply (predicates d).congr
    intro V
    simp only [hu.2,and_true,ind]
    split <;> simp
  · rw [ite_eq_right hu,Nat.zero_mul]
    apply zero_all
    intro V
    apply ite_eq_right
    rintro ⟨hv,hu',he⟩
    apply hu
    exact ⟨⟨hu'.1,by rw [← he]; exact fun _ h => h.1,
      fun x hx => hv.2.2.1 x (hu'.2.2.1 x hx),hu'.2.2.2⟩,he⟩


/-- Number of extensions in which a given vector of S outside D lies in U. -/
def through (r a b : Nat) := if b=a then 0 else gauss (r-(a+1)) (b-(a+1))

theorem through_count (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (x : A) (hx : S x) (hn : ¬ D x) :
    sz (predicates d) (fun U => subs d D S (2^b) U ∧ U x) = through r a b := by
  by_cases h : b=a
  · rw [through,ite_eq_left h]
    apply zero_all
    intro U
    apply ite_eq_right
    rintro ⟨hU,hu⟩
    have he := eq_of_incl hU.2.1 (ha.trans (h ▸ hU.2.2.2.symm))
    exact hn (he.symm ▸ hu)
  · rw [through,ite_eq_right h]
    have hbase := adjoin_base u (z := x) (by rw [ws x hx];exact u.zero)
    have hs : ∀ t, adjoin D x t → S t := by
      rintro t (ht|ht)
      · exact ds _ ht
      · have hh := s.plus (ds _ ht) hx
        rwa [AddCommGroup.sub_add_cancel] at hh
    have he : sz d (adjoin D x) = 2^(a+1) := by
      rw [adjoin_size d u hn,ha,Nat.pow_succ,Nat.mul_comm]
    rw [← relative_count d hbase s hs ws he hr (by omega) br]
    congr 1
    funext U
    apply propext
    constructor
    · rintro ⟨⟨v,dv,vs,e⟩,hv⟩
      refine ⟨v,?_,vs,e⟩
      rintro t (ht|ht)
      · exact dv _ ht
      · have hh := v.plus (dv _ ht) hv
        rwa [AddCommGroup.sub_add_cancel] at hh
    · rintro ⟨v,dv,vs,e⟩
      exact ⟨⟨v,fun t ht => dv t (.inl ht),vs,e⟩,
        dv x (.inr (by rw [AddCommGroup.sub_self];exact u.zero))⟩

def incidents (D E U : A → Prop) := sz d (fun x => E x ∧ ¬ D x ∧ U x)

theorem incidences (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) :
    (predicates d).sum (fun U => if subs d D S (2^b) U then incidents d D E U else 0) =
      (sz d E - sz d D) * through r a b := by
  let f (U : A → Prop) (x : A) := ind (fun x => E x ∧ ¬ D x ∧ U x ∧ subs d D S (2^b) U) x
  refine Eq.trans (b := (predicates d).sum fun U => d.sum (f U)) ?_ ?_
  · apply (predicates d).congr
    intro U
    by_cases h : subs d D S (2^b) U
    · rw [ite_eq_left h]
      apply d.congr
      intro x
      simp [h,f,ind]
    · simp [h,f,ind,d.const]
  · rw [Domain.swap,← difference_sz d de]
    unfold sz
    rw [← d.mulRight]
    apply d.congr
    intro x
    by_cases h : E x ∧ ¬ D x
    · rw [ind,ite_eq_left h,Nat.one_mul,← through_count d u s ds ws ha hr ab br x (es _ h.1) h.2]
      apply (predicates d).congr
      intro U
      simp [f,ind,h.1,h.2,and_comm]
    · rw [ind,ite_eq_right h,Nat.zero_mul]
      apply zero_all
      intro U
      exact ite_eq_right fun he => h ⟨he.1,he.2.1⟩

theorem total_incidences (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) :
    (sz d S - sz d D)*through r a b =
      sz (predicates d) (subs d D S (2^b)) * (2^b - sz d D) := by
  rw [← incidences d u s ds ws ha hr ab br ds (fun _ h => h)]
  unfold sz
  rw [← Domain.mulRight]
  apply (predicates d).congr
  intro U
  by_cases h : subs d D S (2^b) U
  · have he : (fun x => S x ∧ ¬ D x ∧ U x) = fun x => U x ∧ ¬ D x := by
      funext x
      exact propext ⟨fun hx => ⟨hx.2.2,hx.2.1⟩,fun hx => ⟨h.2.2.1 _ hx.1,hx.2,hx.1⟩⟩
    rw [ite_eq_left h,ind,ite_eq_left h,Nat.one_mul,incidents,he,difference_sz d h.2.1,h.2.2.2]
    rfl
  · simp [h,ind]

def bad (D E S : A → Prop) (b : Nat) (U : A → Prop) :=
  subs d D S (2^b) U ∧ meet U E ≠ D

theorem bad_le (u : Base D) (s : Base S) (ds : ∀ x, D x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x) :
    sz (predicates d) (bad d D E S b) ≤ (sz d E - sz d D) * through r a b := by
  rw [← incidences d u s ds ws ha hr ab br de es]
  apply mono
  intro U
  by_cases h : bad d D E S b U
  · rw [ind,ite_eq_left h,ite_eq_left h.1]
    apply (sz_iff (d := d) (p := fun x => E x ∧ ¬ D x ∧ U x)).mpr
    apply Classical.byContradiction
    intro hn
    apply h.2
    funext x
    exact propext ⟨fun hu => Classical.byContradiction fun hd => hn ⟨x,hu.2,hd,hu.1⟩,
      fun hd => ⟨h.1.2.1 _ hd,de _ hd⟩⟩
  · rw [ind,ite_eq_right h]
    exact Nat.zero_le _

theorem difference_pow (h : a ≤ r) : 2^r-2^a = (2^(r-a)-1)*2^a := by
  rw [Nat.sub_mul,Nat.one_mul,Nat.pow_sub_mul_pow 2 h]

/-- The replacement error in cross-multiplied form, valid also when
b = a. The stronger first factor 2^m - 2^a counts the nonzero witnesses. -/
theorem union_bound (u : Base D) (s : Base S) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) :
    sz (predicates d) (bad d D E S b) * (2^(r-a)-1) ≤
      sz (predicates d) (subs d D S (2^b)) * ((2^m-2^a)*(2^(b-a)-1)) := by
  have ds := fun x hx => es x (de x hx)
  have h := Nat.mul_le_mul_right (sz d S - sz d D) (bad_le d u s ds ws ha hr ab br de es)
  rw [Nat.mul_assoc,Nat.mul_comm (through _ _ _),total_incidences d u s ds ws ha hr ab br,
    hr,ha,hm,difference_pow (Nat.le_trans ab br),difference_pow ab] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))


theorem modular (u' : Base U') (du' : ∀ x, D' x → U' x) :
    meet U' (SumMem U D') = SumMem (meet U' U) D' := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx,a,b,ha,hb,rfl⟩
    have h := u'.minus hx (du' b hb)
    rw [show a+b-b=a by grind] at h
    exact ⟨a,b,⟨h,ha⟩,hb,rfl⟩
  · rintro ⟨a,b,⟨ha,hu⟩,hb,rfl⟩
    exact ⟨u'.plus ha (du' b hb),a,b,hu,hb,rfl⟩

omit [IntModule A] in
theorem meet_common (du' : ∀ x, D' x → U' x) :
    meet (meet U' U) D' = meet U D' := by
  funext x
  exact propext ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨du' _ h.2,h.1⟩,h.2⟩⟩

/-- Before and after quotienting by D', intersection cardinalities
differ by the factor |U ∩ D'|, using pullbacks for the quotient spaces. -/
theorem quotient_identity (u : Base U) (u' : Base U') (v : Base D')
    (du' : ∀ x, D' x → U' x) :
    sz d (meet U' U) * sz d D' =
    sz d (meet U D') * sz d (meet U' (SumMem U D')) := by
  rw [modular u' du',sum_size d (meet_base u' u) v,meet_common du']

theorem quotient_intersection (u : Base U) (u' : Base U') (v : Base D')
    (du' : ∀ x, D' x → U' x) (hj : sz d (meet U D') = 2^j) (h : Nat) :
    sz d (meet U' U) = 2^(h+j) ↔
      sz d (meet U' (SumMem U D')) = 2^h * sz d D' := by
  have he := quotient_identity d u u' v du'
  rw [hj] at he
  constructor
  · intro ha
    rw [ha,Nat.add_comm h j,Nat.pow_add,Nat.mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) he.symm
  · intro ha
    rw [ha,← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm j h] at he
    exact Nat.eq_of_mul_eq_mul_right (sz_pos (d := d) _ v.zero) he

omit [IntModule A] in
theorem common_dim (hu : meet U E = D) (de : ∀ x, D' x → E x)
    (hj : sz d (meet D D') = 2^j) : sz d (meet U D') = 2^j := by
  have he : meet U D' = meet D D' := by
    rw [← hu]
    funext x
    exact propext ⟨fun h => ⟨⟨h.1,de _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,hj]

/-- Exact conditional intersection law after replacing U' by a uniform
b'-plane through D'. R = r here is the dimension of S, not of W. -/
theorem quotient_law (s : Base S) (v : Base D') (vs : ∀ x, D' x → S x)
    (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha' : sz d D' = 2^a') (hj : sz d (meet D D') = 2^j)
    (hu : transverse d D E S (2^b) U) (ha'b' : a' ≤ b') (b'r : b' ≤ r)
    (hb : h ≤ b-j) (hb' : h ≤ b'-a') (hfit : b'-a'-h ≤ r-a'-(b-j)) :
    sz (predicates d) (fun U' => subs d D' S (2^b') U' ∧ sz d (meet U' U) = 2^(h+j)) =
      gauss (b-j) h * gauss (r-a'-(b-j)) (b'-a'-h) * 2^((b-j-h)*(b'-a'-h)) := by
  obtain ⟨⟨u,_,us,hu'⟩,hu⟩ := hu
  have hj' := common_dim d hu de hj
  have hjb := sz_mono (d := d) (p := meet U D') (q := U) (fun _ h => h.1)
  rw [hj',hu'] at hjb
  have jb := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hjb
  have hl := sum_dim d u v hu' ha' hj'
  have sub := (u.join_le_iff v s).mpr ⟨us,vs⟩
  have hle := sz_mono (d := d) sub
  rw [hl,hr] at hle
  have hle' := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hle
  have hi := intersection_count d v (u.join v) s u.right_in sub ws hb hb'
    (show b-j ≤ r-a' by omega) hfit
    (by rw [hl,ha',← Nat.pow_add,show b-j+a'=b+a'-j by omega])
    (by rw [hr,ha',Nat.pow_sub_mul_pow 2 (by omega)])
  rw [ha',Nat.pow_sub_mul_pow 2 ha'b',← ha'] at hi
  refine Eq.trans ?_ hi
  congr 1
  funext U'
  apply propext
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨hx,(quotient_intersection d u hx.1 v hx.2.1 hj' h).mp he⟩
  · rintro ⟨hx,he⟩
    exact ⟨hx,(quotient_intersection d u hx.1 v hx.2.1 hj' h).mpr he⟩


theorem ratio_le {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) (h : i*v ≤ j*u) :
    (i:Rat)/u ≤ (j:Rat)/v := by
  have a := Rat.natCast_pos.mpr hu
  have b := Rat.natCast_pos.mpr hv
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos a b)
  rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt a),Rat.mul_comm (u:Rat),
    ← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b),← Rat.natCast_mul,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

theorem ratio_error {i j u v w : Nat} (hu : 0 < u) (hv : 0 < v)
    (h₁ : i*v ≤ j*u+w*u) (h₂ : j*u ≤ i*v+w*u) :
    (i:Rat)/u ≤ (j:Rat)/v+(w:Rat)/v ∧ (j:Rat)/v ≤ (i:Rat)/u+(w:Rat)/v := by
  have a := Rat.natCast_pos.mpr hu
  have b := Rat.natCast_pos.mpr hv
  have e (x : Nat) : (x:Rat)/v*((u:Rat)*v) = (x:Rat)*u := by
    rw [Rat.mul_comm (u:Rat),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b)]
  have f : (i:Rat)/u*((u:Rat)*v) = (i:Rat)*v := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt a)]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos a b)
  · rw [Rat.add_mul,f,e,e,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr h₁
  · rw [Rat.add_mul,e,f,e,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr h₂

def prob {X : Type} (d : Domain X) (s e : X → Prop) :=
  (sz d (fun x => s x ∧ e x) : Rat) / (sz d s : Rat)

theorem conditional_error {X : Type} (o : Domain X) {s t : X → Prop}
    (h : ∀ x, t x → s x) (hp : 0 < sz o t) (e : X → Prop) :
    let w := (sz o (fun x => s x ∧ ¬t x) : Rat) / sz o s
    prob o t e ≤ prob o s e+w ∧ prob o s e ≤ prob o t e+w := by
  let g := sz o t
  let v := sz o s
  let w := sz o (fun x => s x ∧ ¬t x)
  let i := sz o (fun x => t x ∧ e x)
  let j := sz o (fun x => s x ∧ e x)
  have hv : v = g+w := sz_remove o h
  have hig : i ≤ g := sz_mono (fun _ h => h.1)
  have hij : i ≤ j := sz_mono (fun _ he => ⟨h _ he.1,he.2⟩)
  have hji : j ≤ i+w := by
    have h' := sz_remove o (p := fun x => s x ∧ e x) (q := fun x => t x ∧ e x)
      (fun _ he => ⟨h _ he.1,he.2⟩)
    exact Nat.le_trans (Nat.le_of_eq h') (Nat.add_le_add_left (sz_mono
      (fun _ he => ⟨he.1.1,fun ht => he.2 ⟨ht,he.1.2⟩⟩)) _)
  have hgv : g ≤ v := sz_mono h
  apply ratio_error hp (Nat.lt_of_lt_of_le hp hgv)
  · change i*v ≤ j*g+w*g
    rw [hv,Nat.mul_add,Nat.mul_comm i w]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hij) (Nat.mul_le_mul_left _ hig)
  · change j*g ≤ i*v+w*g
    apply Nat.le_trans (Nat.mul_le_mul_right g hji)
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left i hgv) _

def cost (m r a b : Nat) := ((2^m*(2^(b-a)-1) : Nat) : Rat) / ((2^(r-a)-1 : Nat) : Rat)

/-- Total variation estimate for replacing the exact intersection
condition by containment. The event is an arbitrary set of subspaces. -/
theorem replacement (u : Base D) (s : Base S) (de : ∀ x, D x → E x) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (ha : sz d D = 2^a) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (ab : a ≤ b) (br : b ≤ r) (ar : a < r)
    (hp : 0 < sz (predicates d) (transverse d D E S (2^b))) (f : (A → Prop) → Prop) :
    let o := predicates d
    let exactLaw := prob o (transverse d D E S (2^b)) f
    let relaxed := prob o (subs d D S (2^b)) f
    exactLaw ≤ relaxed + cost m r a b ∧ relaxed ≤ exactLaw + cost m r a b := by
  let P := subs d D S (2^b)
  let T := transverse d D E S (2^b)
  have ht : ∀ U, T U → P U := fun _ ht => ht.1
  have hbad : (fun U => P U ∧ ¬ T U) = bad d D E S b := by
    funext U
    exact propext ⟨fun h => ⟨h.1,fun he => h.2 ⟨h.1,he⟩⟩,fun h => ⟨h.1,fun he => h.2 he.2⟩⟩
  have herr : (sz (predicates d) (fun U => P U ∧ ¬ T U) : Rat) / sz (predicates d) P ≤
      cost m r a b := by
    rw [hbad]
    have h2 := Nat.lt_two_pow_self (n := r-a)
    apply ratio_le (Nat.lt_of_lt_of_le hp (sz_mono ht)) (by omega)
    rw [Nat.mul_comm (2^m*(2^(b-a)-1))]
    exact Nat.le_trans (union_bound d u s de es ws ha hm hr ab br)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have h₀ := conditional_error (predicates d) ht hp f
  exact ⟨Rat.le_trans h₀.1 (Rat.add_le_add_left.mpr herr),
    Rat.le_trans h₀.2 (Rat.add_le_add_left.mpr herr)⟩

end
end Dicyclic.RelativeFlags

end
section -- KernelFlags

/-! Uniform kernels of full binary matrices in actual elementary
abelian subgroups. Coordinate tuples and column enumeration are the
ones used by the matrix test in the limiting experiment. -/

namespace Dicyclic.KernelFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {U S T : A → Prop} {m n r c b : Nat}

def unitDomain : Domain Unit := ⟨[()],by simp,fun u => by cases u; simp⟩
def boolDomain : Domain Bool := ⟨[false,true],by decide,fun u => by cases u <;> simp⟩

def vecDomain : (n : Nat) → Domain (V n)
  | 0 => unitDomain
  | n+1 => prodDomain boolDomain (vecDomain n)

def matDomain (r : Nat) : (c : Nat) → Domain (Mat r c)
  | 0 => unitDomain
  | c+1 => prodDomain (vecDomain r) (matDomain r c)

theorem vec_sum (n : Nat) (f : V n → Nat) : (vecDomain n).sum f = vectors n f := by
  induction n with
  | zero => exact Nat.add_zero _
  | succ n ih =>
    rw [vecDomain,product_sum boolDomain (vecDomain n),vectors]
    change (vecDomain n).sum (fun v => f (false,v)) +
      ((vecDomain n).sum (fun v => f (true,v)) + 0) = _
    rw [ih,ih,Nat.add_zero]

theorem mat_sum (r c : Nat) (f : Mat r c → Nat) :
    (matDomain r c).sum f = matrices r c f := by
  induction c with
  | zero => exact Nat.add_zero _
  | succ c ih =>
    rw [matDomain,product_sum (vecDomain r) (matDomain r c),matrices,vec_sum]
    simp only [ih]

theorem vec_card (r : Nat) : (vecDomain r).card = 2^r := by
  rw [Domain.card,vec_sum,vectors_const,Nat.mul_one]

theorem mat_card (r c : Nat) : (matDomain r c).card = 2^(r*c) := by
  rw [Domain.card,mat_sum,matrices_const,Nat.mul_one]

theorem vec_left (r : Nat) (x : V r) : add r (zero r) x = x := by
  rw [add_comm,add_zero]

theorem vec_shuffle (r : Nat) (a b c d : V r) :
    add r (add r a b) (add r c d) = add r (add r a c) (add r b d) := by
  rw [add_assoc,add_assoc,← add_assoc r b c,add_comm r b c, add_assoc]

theorem act_add (r c : Nat) (M : Mat r c) (x y : V c) :
    act r c M (add c x y) = add r (act r c M x) (act r c M y) := by
  induction c with
  | zero => exact (add_self _ _).symm
  | succ c ih =>
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    cases a <;> cases b <;> simp only [add,act,Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true, Bool.false_eq_true,ite_false,ite_true,ih]
    · exact add_assoc _ _ _ _
    · rw [add_assoc,add_assoc,add_comm _ M.1]
    · rw [vec_shuffle r _ M.1,add_self,add_zero]

theorem act_eq (r c : Nat) (M : Mat r c) (x y : V c) :
    act r c M (add c x y) = zero r ↔ act r c M x = act r c M y := by
  rw [act_add,eq_iff]

theorem mat_ext (M N : Mat r c) (h : ∀ x, act r c M x = act r c N x) : M=N := by
  induction c with
  | zero => cases M; cases N; rfl
  | succ c ih =>
    refine Prod.ext ?_ (ih _ _ (fun x => h (false,x)))
    have he := h (true,zero c)
    simpa only [act,ite_true,act_zero,vec_left] using he

theorem matrix_exists (f : V c → V r)
    (ha : ∀ x y, f (add c x y) = add r (f x) (f y)) :
    ∃ M : Mat r c, ∀ x, act r c M x = f x := by
  induction c with
  | zero =>
    refine ⟨(),?_⟩
    intro x
    have h := ha x x
    rw [add_self,add_self] at h
    cases x
    exact h.symm
  | succ c ih =>
    obtain ⟨M,hM⟩ := ih (fun x => f (false,x)) (fun x y => ha (false,x) (false,y))
    refine ⟨(f (true,zero c),M),?_⟩
    rintro ⟨a,x⟩
    cases a
    · exact hM _
    · have e := ha (false,x) (true,zero c)
      rw [add,add_zero] at e
      exact (congrArg (fun y => add r y (f (true,zero c))) (hM x)).trans e.symm

structure Basis (U : A → Prop) (c : Nat) where
  map : V c → A
  zero : map (MatrixHit.zero c) = 0
  add : ∀ x y, map (MatrixHit.add c x y) = map x + map y
  inj : Function.Injective map
  range : ∀ a, U a ↔ ∃ x, map x = a

def ker (e : Basis U c) (M : Mat r c) (a : A) :=
  ∃ x, e.map x = a ∧ act r c M x = zero r

namespace Basis

theorem mem (e : Basis U c) (x : V c) : U (e.map x) := (e.range _).mpr ⟨x,rfl⟩

theorem base (e : Basis U c) : Base U where
  zero := (e.range _).mpr ⟨_,e.zero⟩
  plus := by
    intro a b ha hb
    obtain ⟨x,rfl⟩ := (e.range _).mp ha
    obtain ⟨y,rfl⟩ := (e.range _).mp hb
    rw [← e.add]
    exact e.mem _
  neg := by
    intro a ha
    obtain ⟨x,rfl⟩ := (e.range _).mp ha
    have h := e.add x x
    rw [add_self,e.zero] at h
    rw [show -e.map x=e.map x by grind]
    exact e.mem _

theorem elementary (e : Basis U c) (a : A) (ha : U a) : W a := by
  obtain ⟨x,rfl⟩ := (e.range _).mp ha
  rw [W,← e.add,add_self,e.zero]

theorem size (e : Basis U c) (d : Domain A) : sz d U = 2^c := by
  rw [← vec_card,← sz_full,sz_inj _ d e.map _ (fun _ _ _ _ h => e.inj h)]
  congr 1
  funext a
  simp only [e.range,true_and]

def start (A : Type) [IntModule A] : Basis (fun a : A => a=0) 0 where
  map _ := 0
  zero := rfl
  add _ _ := (AddCommMonoid.zero_add _).symm
  inj := by rintro ⟨⟩ ⟨⟩ _; rfl
  range a := ⟨fun e => ⟨(),e.symm⟩,fun ⟨_,e⟩ => e.symm⟩

def next (e : Basis U c) (a : A) (wa : W a) (na : ¬ U a) :
    Basis (adjoin U a) (c+1) where
  map x := if x.1 then e.map x.2 + a else e.map x.2
  zero := e.zero
  add := by
    rintro ⟨b,x⟩ ⟨b',y⟩
    unfold W at wa
    cases b <;> cases b' <;> simp only [MatrixHit.add,e.add,Bool.false_xor,
      Bool.true_xor,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] <;> grind
  inj := by
    rintro ⟨b,x⟩ ⟨b',y⟩ he
    have hx := e.mem x
    have hy := e.mem y
    have hxy := outside e.base na _ hx
    have hyx := outside e.base na _ hy
    cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_true,ite_false] at he
    · exact Prod.ext rfl (e.inj he)
    · exact False.elim (hxy (by rw [he,show e.map y+a-a=e.map y by grind]; exact hy))
    · exact False.elim (hyx (by rw [← he,show e.map x+a-a=e.map x by grind]; exact hx))
    · exact Prod.ext rfl (e.inj (by grind))
  range x := by
    constructor
    · rintro (h|h)
      · obtain ⟨v,rfl⟩ := (e.range _).mp h
        exact ⟨(false,v),rfl⟩
      · obtain ⟨v,hv⟩ := (e.range _).mp h
        exact ⟨(true,v),show e.map v+a=x by rw [hv,AddCommGroup.sub_add_cancel]⟩
    · rintro ⟨⟨b,v⟩,rfl⟩
      cases b
      · exact Or.inl (e.mem v)
      · exact Or.inr (show U (e.map v+a-a) by rw [show e.map v+a-a=e.map v by grind];exact e.mem _)

end Basis


theorem basis_extension (d : Domain A) (e : Basis S m)
    (u : Base U) (su : ∀ x, S x → U x) (wu : ∀ x, U x → W x) :
    ∃ k, ∃ t : Basis U (m+k), ∀ x, t.map (pad m k x) = e.map x := by
  have step (l : List A) : ∃ k T, ∃ t : Basis T (m+k),
      (∀ x, T x → U x) ∧ (∀ x, x ∈ l → U x → T x) ∧
      (∀ x, t.map (pad m k x) = e.map x) := by
    induction l with
    | nil => exact ⟨0,S,e,su,by simp,fun _ => rfl⟩
    | cons a l ih =>
      obtain ⟨k,T,t,tu,all,h⟩ := ih
      by_cases ha : U a ∧ ¬T a
      · refine ⟨k+1,adjoin T a,t.next a (wu a ha.1) ha.2,?_,?_,h⟩
        · rintro x (hx|hx)
          · exact tu _ hx
          · have h' := u.plus (tu _ hx) ha.1
            rwa [AddCommGroup.sub_add_cancel] at h'
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|hx
          · exact .inr (by rw [AddCommGroup.sub_self]; exact t.base.zero)
          · exact .inl (all _ hx hu)
      · refine ⟨k,T,t,tu,?_,h⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Classical.byContradiction fun hn => ha ⟨hu,hn⟩
        · exact all _ hx hu
  obtain ⟨k,T,t,tu,all,h⟩ := step d.items
  have ht : T = U := funext fun x => propext ⟨tu x,all _ (d.complete _)⟩
  subst T
  exact ⟨k,t,h⟩

theorem basis_extend (d : Domain A) (e : Basis S m)
    (u : Base U) (su : ∀ x, S x → U x) (wu : ∀ x, U x → W x)
    (hu : sz d U = 2^(m+n)) :
    ∃ t : Basis U (m+n), ∀ x, t.map (pad m n x) = e.map x := by
  obtain ⟨k,t,h⟩ := basis_extension d e u su wu
  have he := InternalBounds.pow_inj.mp ((t.size d).symm.trans hu)
  have hkn : k=n := by omega
  subst k
  exact ⟨t,h⟩

theorem basis_exists (d : Domain A) (u : Base U) (wu : ∀ x, U x → W x)
    (hu : sz d U = 2^n) : Nonempty (Basis U n) := by
  obtain ⟨k,t,_⟩ := basis_extension d (Basis.start A) u (by rintro _ rfl;exact u.zero) wu
  have he := InternalBounds.pow_inj.mp ((t.size d).symm.trans hu)
  exact he ▸ (show Nonempty (Basis U (0+k)) from ⟨t⟩)

theorem size_map {X Y : Type} (a : Domain X) (b : Domain Y) {s : X → Prop} {t : Y → Prop}
    (f : X → Y) (hm : ∀ x, s x → t (f x))
    (hi : ∀ x y, s x → s y → f x = f y → x=y)
    (hs : ∀ y, t y → ∃ x, s x ∧ f x = y) :
    sz a s = sz b t := by
  rw [sz_inj a b f s hi]
  congr 1
  funext y
  exact propext ⟨fun ⟨x,hx,he⟩ => he ▸ hm x hx,hs y⟩

theorem ker_iff (e : Basis U c) (M : Mat r c) (x : V c) :
    ker e M (e.map x) ↔ act r c M x = zero r :=
  ⟨fun ⟨_,h,he⟩ => e.inj h ▸ he,fun h => ⟨x,rfl,h⟩⟩

theorem ker_base (e : Basis U c) (M : Mat r c) : Base (ker e M) where
  zero := ⟨_,e.zero,act_zero ..⟩
  plus := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    rw [← e.add,ker_iff,act_add,hx,hy,add_zero]
  neg := by
    rintro _ ⟨x,rfl,hx⟩
    have h := e.elementary _ (e.mem x)
    unfold W at h
    rw [show -e.map x=e.map x by grind,ker_iff]
    exact hx

theorem ker_le (e : Basis U c) (M : Mat r c) (a : A) (ha : ker e M a) : U a := by
  obtain ⟨x,rfl,_⟩ := ha
  exact e.mem x

theorem ker_size (e : Basis U c) (d : Domain A) (M : Mat r c) :
    sz d (ker e M) = sz (vecDomain c) (fun x => act r c M x = zero r) := by
  symm
  refine size_map _ _ e.map (fun _ h => (ker_iff e M _).mpr h)
    (fun _ _ _ _ he => e.inj he) ?_
  rintro a ⟨x,hx,he⟩
  exact ⟨x,he,hx⟩

theorem vec_fiber (M : Mat r c) (y : V c) :
    sz (vecDomain c) (fun x => True ∧ act r c M x = act r c M y) =
    sz (vecDomain c) (fun x => act r c M x = zero r) := by
  refine size_map _ _ (fun x => add c x y) (fun x h => (act_eq _ _ _ _ _).mpr h.2) ?_ ?_
  · intro x z _ _ e
    simpa only [add_twice] using congrArg (fun t => add c t y) e
  · intro z hz
    refine ⟨add c z y,⟨trivial,?_⟩,add_twice ..⟩
    rw [act_add,hz,vec_left]

theorem full_size (e : Basis U c) (d : Domain A) (M : Mat r c) (h : full r c M) :
    2^c = sz d (ker e M) * 2^r := by
  rw [ker_size,← vec_card,← vec_card,← sz_full,← sz_full]
  apply uniform_fibers (vecDomain c) (vecDomain r) (act r c M) _ _ _ (fun _ _ => trivial)
  intro b _
  obtain ⟨y,rfl⟩ := h b
  exact vec_fiber M y

theorem full_kernel (e : Basis U c) (d : Domain A) (M : Mat r c) (h : full r c M)
    (rc : r ≤ c) : subs d (fun x => x=0) U (2^(c-r)) (ker e M) := by
  have hs := full_size e d M h
  exact ⟨ker_base e M,by rintro _ rfl;exact (ker_base e M).zero,ker_le e M,
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r)
      (hs.symm.trans (Nat.pow_sub_mul_pow _ rc).symm)⟩


theorem ker_count (e : Basis U c) (d : Domain A) (M : Mat r c) :
    sz d (ker e M) = kerSize r c M := by
  rw [ker_size,sz,vec_sum]
  rfl

theorem ker_restrict (e : Basis S m) (t : Basis U (m+n))
    (h : ∀ x, t.map (pad m n x) = e.map x) (M : Mat r (m+n)) :
    meet (ker t M) S = ker e (restrictCols r m n M) := by
  funext a
  apply propext
  constructor
  · rintro ⟨ha,hs⟩
    obtain ⟨x,rfl⟩ := (e.range _).mp hs
    rw [← h,ker_iff,act_pad] at ha
    exact (ker_iff e _ x).mpr ha
  · rintro ⟨x,rfl,hx⟩
    exact ⟨by rw [← h,ker_iff,act_pad];exact hx,e.mem x⟩

theorem common_count {a b l k : Nat} (d : Domain A) (e : Basis S m)
    (u : Basis U (m+a)) (v : Basis T (m+b))
    (hu : ∀ x, u.map (pad m a x) = e.map x)
    (hv : ∀ x, v.map (pad m b x) = e.map x)
    (M : Mat l (m+a)) (N : Mat k (m+b)) :
    sz d (meet (meet (ker u M) S) (meet (ker v N) S)) =
      commonSize l k m a b M N := by
  rw [ker_restrict e u hu,ker_restrict e v hv,common_ker,← ker_count e d]
  congr 1
  funext x
  by_cases h : S x
  · obtain ⟨y,rfl⟩ := (e.range x).mp h
    simp only [Flags.meet,ker_iff,act_stack,← join_zero,join_inj]
  · exact propext ⟨fun hx => (h (ker_le e _ _ hx.1)).elim,
      fun hx => (h (ker_le e _ _ hx)).elim⟩


/-- A binary matrix representing a surjection with the prescribed
kernel. The coordinates in the range are chosen in the genuine quotient. -/
theorem prescribe (e : Basis U c) (d : Domain A) (rc : r ≤ c)
    (hs : subs d (fun x => x=0) U (2^(c-r)) S) :
    ∃ M : Mat r c, full r c M ∧ ker e M = S := by
  let s : Point A := ⟨S,hs.1⟩
  let u : Point A := ⟨U,e.base⟩
  let q := Cover.quotient s
  let t := q.push u
  have ht : q.pull t = u := by
    apply q.pull_push
    intro a ha
    exact hs.2.2.1 _ ((zero_iff s a).mp ha)
  have wt : ∀ x, t.val x → W x := by
    rintro _ ⟨a,ha,rfl⟩
    rw [W,← q.adds,show a+a=0 from e.elementary _ ha,q.zero]
  have st : sz (spaces d s) t.val = 2^r := by
    have hh := pull_size d s t
    change sz d (q.pull t).val = sz d S * sz (spaces d s) t.val at hh
    rw [ht,show u.val=U from rfl,e.size,hs.2.2.2] at hh
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (c-r))
    rw [← hh,Nat.pow_sub_mul_pow _ rc]
  obtain ⟨v⟩ := basis_exists _ t.property wt st
  have hit (x : V c) : ∃ y, v.map y = q.map (e.map x) :=
    (v.range _).mp ⟨_,e.mem _,rfl⟩
  let f (x : V c) := Classical.choose (hit x)
  have hf (x : V c) : v.map (f x) = q.map (e.map x) := Classical.choose_spec (hit x)
  have fa (x y : V c) : f (add c x y) = add r (f x) (f y) := by
    apply v.inj
    rw [v.add,hf,hf,hf,e.add,q.adds]
  obtain ⟨M,hM⟩ := matrix_exists f fa
  refine ⟨M,?_,?_⟩
  · intro y
    obtain ⟨a,ha,he⟩ := v.mem y
    obtain ⟨x,rfl⟩ := (e.range a).mp ha
    exact ⟨x,by rw [hM];exact v.inj ((hf x).trans he)⟩
  · funext a
    apply propext
    constructor
    · rintro ⟨x,rfl,hx⟩
      rw [hM] at hx
      exact (zero_iff s _).mp ((hf x).symm.trans ((congrArg v.map hx).trans v.zero))
    · intro ha
      obtain ⟨x,rfl⟩ := (e.range a).mp (hs.2.2.1 _ ha)
      rw [ker_iff,hM]
      exact v.inj ((hf x).trans (((zero_iff s _).mpr ha).trans v.zero.symm))

theorem same_fibers (e : Basis U c) {M N : Mat r c} (h : ker e M = ker e N)
    (x y : V c) : act r c M x = act r c M y ↔ act r c N x = act r c N y := by
  rw [← act_eq,← act_eq,← ker_iff e,← ker_iff e,h]

theorem factor_through (e : Basis U c) {M N : Mat r c}
    (hm : full r c M) (he : ker e M = ker e N) :
    ∃ F : Mat r r, Function.Injective (act r r F) ∧
      ∀ x, act r r F (act r c M x) = act r c N x := by
  let f (x : V r) := act r c N (Classical.choose (hm x))
  have hf (x : V c) : f (act r c M x) = act r c N x :=
    (same_fibers e he _ _).mp (Classical.choose_spec (hm _))
  have hf' (x y : V r) : f (add r x y) = add r (f x) (f y) := by
    obtain ⟨u,rfl⟩ := hm x
    obtain ⟨v,rfl⟩ := hm y
    rw [← act_add,hf,hf,hf,act_add]
  obtain ⟨F,hF⟩ := matrix_exists f hf'
  refine ⟨F,?_,fun x => (hF _).trans (hf x)⟩
  intro x y
  obtain ⟨u,rfl⟩ := hm x
  obtain ⟨v,rfl⟩ := hm y
  rw [hF,hF,hf,hf]
  exact (same_fibers e he u v).mpr

theorem finite_surj {X : Type} (D : Domain X) (f : X → X) (hf : Function.Injective f) :
    Function.Surjective f := by
  have h := sz_inj D D f (fun _ => True) (fun _ _ _ _ h => hf h)
  have he := eq_of_incl (fun _ _ => trivial) h.symm
  intro y
  have hy : (fun z => ∃ x, True ∧ f x=z) y := he.symm ▸ trivial
  exact ⟨hy.choose,hy.choose_spec.2⟩

def invertible (r : Nat) := sz (matDomain r r) (fun F => Function.Injective (act r r F))

theorem invertible_pos (r : Nat) : 0 < invertible r := by
  obtain ⟨M,hm⟩ := matrix_exists (fun x : V r => x) (fun _ _ => rfl)
  exact sz_pos M (fun x y h => (hm x).symm.trans (h.trans (hm y)))

theorem kernel_multiplicity (e : Basis U c) (d : Domain A) (rc : r ≤ c)
    (hs : subs d (fun x => x=0) U (2^(c-r)) S) :
    sz (matDomain r c) (fun M => full r c M ∧ ker e M = S) = invertible r := by
  obtain ⟨M,hm,he⟩ := prescribe e d rc hs
  have ht (F : Mat r r) : ∃ N : Mat r c, ∀ x, act r c N x = act r r F (act r c M x) :=
    matrix_exists _ (by intro x y; rw [act_add,act_add])
  let f (F : Mat r r) := Classical.choose (ht F)
  have hf (F : Mat r r) (x : V c) : act r c (f F) x = act r r F (act r c M x) :=
    Classical.choose_spec (ht F) x
  unfold invertible
  symm
  refine size_map _ _ f ?_ ?_ ?_
  · intro G hg
    constructor
    · intro y
      obtain ⟨a,rfl⟩ := finite_surj (vecDomain r) _ hg y
      obtain ⟨b,rfl⟩ := hm a
      exact ⟨b,hf _ _⟩
    · rw [← he]
      funext a
      apply propext
      constructor
      · rintro ⟨x,rfl,hx⟩
        rw [hf] at hx
        exact ⟨x,rfl,hg (hx.trans (act_zero r r G).symm)⟩
      · rintro ⟨x,rfl,hx⟩
        exact ⟨x,rfl,by rw [hf,hx,act_zero]⟩
  · intro G H _ _ h
    apply mat_ext
    intro y
    obtain ⟨x,rfl⟩ := hm y
    rw [← hf,← hf,h]
  · intro N hn
    obtain ⟨F,hF,hf'⟩ := factor_through e hm (he.trans hn.2.symm)
    exact ⟨F,hF,mat_ext _ _ (fun x => (hf _ x).trans (hf' x))⟩


/-- The pushforward of column counting under the kernel map on the
full-rank event. Each b-plane has |GL(r,2)| preimages for b=c-r. -/
theorem kernel_pushforward (e : Basis U c) (d : Domain A) (rc : r ≤ c)
    (f : (A → Prop) → Nat) :
    matrices r c (fun M => if full r c M then f (ker e M) else 0) =
      (predicates d).sum (fun S => if subs d (fun x => x=0) U (2^(c-r)) S then f S else 0) *
      invertible r := by
  rw [← mat_sum,(matDomain r c).split (predicates d) (ker e),← Domain.mulRight]
  apply (predicates d).congr
  intro S
  by_cases hs : subs d (fun x => x=0) U (2^(c-r)) S
  · rw [ite_eq_left hs,← kernel_multiplicity e d rc hs,sz,← Domain.mulLeft]
    apply (matDomain r c).congr
    intro M
    by_cases hM : ker e M=S <;> by_cases he : full r c M <;> simp [ind,hM,he]
  · rw [ite_eq_right hs,Nat.zero_mul]
    apply zero_all
    intro M
    by_cases he : full r c M
    · exact ite_eq_right (fun (h : ker e M=S) => hs (h ▸ full_kernel e d M he rc))
    · simp [he]

theorem event_count (e : Basis U c) (d : Domain A) (rc : r ≤ c)
    (P : (A → Prop) → Prop) :
    matrices r c (fun M => if P (ker e M) ∧ full r c M then 1 else 0) =
      sz (predicates d) (fun S => subs d (fun x => x=0) U (2^(c-r)) S ∧ P S) *
      invertible r := by
  have he := kernel_pushforward e d rc (ind P)
  refine Eq.trans ?_ (Eq.trans he ?_)
  · apply congrArg (matrices r c)
    funext M
    by_cases h : full r c M <;> simp [ind,h]
  · congr 1
    apply (predicates d).congr
    intro S
    by_cases h : subs d (fun x => x=0) U (2^(c-r)) S <;> simp [ind,h]

theorem full_count (e : Basis U c) (d : Domain A) (rc : r ≤ c) :
    matrices r c (fun M => if full r c M then 1 else 0) =
      sz (predicates d) (subs d (fun x => x=0) U (2^(c-r))) * invertible r :=
  kernel_pushforward e d rc (fun _ => 1)

theorem uniform_kernel (e : Basis U c) (d : Domain A) (rc : r ≤ c)
    (P : (A → Prop) → Prop) :
    givenFull r c (fun M => P (ker e M)) =
      RelativeFlags.prob (predicates d) (subs d (fun x => x=0) U (2^(c-r))) P := by
  rw [givenFull,event_count e d rc,full_count e d rc,RelativeFlags.prob,
    Rat.natCast_mul,Rat.natCast_mul,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (invertible_pos r)))
  grind

/-- Replacing a uniform b-plane in U by the kernel of an unrestricted
(c-b)-by-c binary matrix costs at most 2^(-b) on any event. -/
theorem kernel_error (e : Basis U c) (d : Domain A) (bc : b ≤ c)
    (P : (A → Prop) → Prop) :
    Variation.Close (RelativeFlags.prob (predicates d) (subs d (fun x => x=0) U (2^b)) P)
      (prob (c-b) c (fun M => P (ker e M))) (Tails.q b) := by
  have hh := condition_event (c-b) c (Nat.sub_le ..) (fun M => P (ker e M))
  rw [uniform_kernel e d (Nat.sub_le ..),show c-(c-b)=b by omega] at hh
  exact hh

end
end Dicyclic.KernelFlags

end
section -- GaussianProducts

/-!
Product formulas for the binary incidence counts. The dimensions refer
to a quotient by an arbitrary common subspace, as in intersection_count.
The Gaussian coefficients are identified with the Newton basis and
the rational product factors used in the variation estimates.
-/
namespace Dicyclic.GaussianProducts

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation

private theorem absent {n k : Nat} (h : n < k) : Flags.gauss n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => simp [Flags.gauss]
    | succ n => rw [Flags.gauss,Nat.add_sub_cancel,ih (by omega)];simp

private theorem shift {n k : Nat} (h : k ≤ n) :
    Flags.gauss n (k+1) * (2^(k+1)-1) = Flags.gauss n k * (2^(n-k)-1) := by
  by_cases he : n=k
  · rw [he,absent (by omega : k < k+1),Nat.sub_self,Nat.pow_zero,
      Nat.sub_self,Nat.mul_zero,Nat.zero_mul]
  obtain _|n := n
  · omega
  obtain ⟨a,b⟩ := Flags.gaussian_rules n k (by omega)
  exact Eq.trans a b

theorem pascal (n k : Nat) :
    Flags.gauss (n+1) (k+1) = 2^(k+1)*Flags.gauss n (k+1) + Flags.gauss n k := by
  by_cases h : k ≤ n
  · apply Nat.eq_of_mul_eq_mul_right (Flags.two_lt k)
    rw [(Flags.gaussian_rules n k h).1,Nat.add_mul,Nat.mul_assoc,shift h]
    have e : 2^(n+1)-1 = 2^(k+1)*(2^(n-k)-1) + (2^(k+1)-1) := by
      rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,show k+1+(n-k) = n+1 by omega]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ n+1 by omega)
      have := Nat.two_pow_pos (k+1)
      omega
    rw [e]
    grind
  rw [absent (by omega : n+1 < k+1),absent (by omega : n < k+1),absent (by omega : n < k),
    Nat.mul_zero,Nat.add_zero]

theorem newton (n k : Nat) : (Newton.g n k : Rat) = (Flags.gauss n k : Rat) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Newton.g,Flags.gauss]
    | succ k => rw [absent (by omega : 0 < k+1),Newton.g,Rat.natCast_ofNat]
  | succ n ih =>
    cases k with
    | zero => simp [Newton.g,Flags.gauss]
    | succ k =>
      rw [Newton.g,ih,ih,pascal,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]


private theorem reduce_odd (n : Nat) : ((2^n-1 : Nat) : Rat) * q n = 1 - q n := by
  rw [cast_minus (show 1 ≤ 2^n from Nat.two_pow_pos _),Rat.natCast_ofNat]
  have := q_clear n
  grind

theorem scaled {n k : Nat} (h : k ≤ n) :
    (Flags.gauss n k : Rat) * q (k*(n-k)) = P n * recip k * recip (n-k) := by
  induction k generalizing n with
  | zero =>
    rw [Flags.gauss,Nat.zero_mul,Nat.sub_zero,Rat.natCast_ofNat,q_zero,
      show recip 0 = 1 by decide +kernel,Rat.mul_one,Rat.mul_one,P_cancel]
  | succ k ih =>
    obtain _|n := n
    · omega
    have hk : k ≤ n := by omega
    have e := congrArg (fun a : Nat => (a : Rat)) (Flags.gaussian_rules n k hk).1
    rw [Rat.natCast_mul,Rat.natCast_mul] at e
    have hq : q ((k+1)*(n-k)) * q (k+1) = q (k*(n-k)) * q (n+1) := by
      rw [← q_add,← q_add,Nat.succ_mul,show k*(n-k)+(n-k)+(k+1)=k*(n-k)+(n+1) by omega]
    have aux : (Flags.gauss (n+1) (k+1) : Rat) * q ((k+1)*(n-k)) * (1 - q (k+1)) =
        P n * recip k * recip (n-k) * (1 - q (n+1)) := by
      rw [← ih hk,← reduce_odd,← reduce_odd]
      grind
    have hh : 0 < 1-q (k+1) := by
      rw [q_step]
      have := q_one k
      grind
    rw [Nat.add_sub_add_right,P]
    have := inv_step k
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hh <;> rw [aux,← this] <;> grind

theorem product {n k : Nat} (h : k ≤ n) :
    (Flags.gauss n k : Rat) = (2:Rat)^(k*(n-k)) * (P n * recip k * recip (n-k)) := by
  rw [← scaled h]
  have hq := q_clear (k*(n-k))
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at hq
  grind

theorem positive {n k : Nat} (h : k ≤ n) : 0 < (Flags.gauss n k : Rat) := by
  rw [product h]
  exact Rat.mul_pos (Rat.pow_pos (by decide +kernel))
    (Rat.mul_pos (Rat.mul_pos (P_pos _) (recip_pos _)) (recip_pos _))


def ways (n a b h : Nat) : Nat :=
  Flags.gauss a h * Flags.gauss (n-a) (b-h) * 2^((a-h)*(b-h))

def chance (n a b h : Nat) : Rat :=
  (ways n a b h : Rat) / (Flags.gauss n b : Rat)

theorem exponent {n a b h : Nat} (ha : h ≤ a) (hb : h ≤ b)
    (ar : a ≤ n) (br : b-h ≤ n-a) :
    b*(n-b) = h*(a-h) + (b-h)*(n-a-(b-h)) + (a-h)*(b-h) + h*(n-a-(b-h)) := by
  have hx : n-b = (a-h)+(n-a-(b-h)) := by omega
  rw [hx]
  have hh : b = h + (b-h) := by omega
  conv => lhs; lhs; rw [hh]
  grind

theorem numerator {n a b h : Nat} (ha : h ≤ a) (hb : h ≤ b)
    (ar : a ≤ n) (br : b-h ≤ n-a) :
    (ways n a b h : Rat) * q (b*(n-b)) =
      q (h*(n-a-(b-h))) * (P a * recip h * recip (a-h)) *
        (P (n-a) * recip (b-h) * recip (n-a-(b-h))) := by
  rw [ways,Rat.natCast_mul,Rat.natCast_mul,exponent ha hb ar br,
    q_add,q_add,q_add,← scaled ha,← scaled br]
  have he := q_clear ((a-h)*(b-h))
  rw [show (Flags.gauss a h : Rat) * (Flags.gauss (n-a) (b-h) : Rat) *
    ((2^((a-h)*(b-h)) : Nat) : Rat) *
    (q (h*(a-h)) * q ((b-h)*(n-a-(b-h))) * q ((a-h)*(b-h)) * q (h*(n-a-(b-h)))) =
    q (h*(n-a-(b-h))) * ((Flags.gauss a h : Rat) * q (h*(a-h))) *
    ((Flags.gauss (n-a) (b-h) : Rat) * q ((b-h)*(n-a-(b-h)))) *
    (((2^((a-h)*(b-h)) : Nat) : Rat) * q ((a-h)*(b-h))) by grind,he,Rat.mul_one]

theorem intersection {n a b h : Nat} (ha : h ≤ a) (hb : h ≤ b)
    (ar : a ≤ n) (br : b-h ≤ n-a) :
    chance n a b h =
      q (h*(n-a-(b-h))) * (recip h * recip (n-a-(b-h))) * interFactor n a b h := by
  have x : b ≤ n := by omega
  have hh : 0 < (Flags.gauss n b : Rat) * q (b*(n-b)) := Rat.mul_pos (positive x) (q_pos _)
  have hx : chance n a b h * ((Flags.gauss n b : Rat) * q (b*(n-b))) =
       (ways n a b h : Rat) * q (b*(n-b)) := by
    rw [chance,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (positive x))]
  have h₁ := P_cancel n
  have h₂ := P_cancel b
  have h₃ := P_cancel (n-b)
  have ht : P b * P (n-b) * recip n * (P n * recip b * recip (n-b)) = 1 := by
    rw [show P b * P (n-b) * recip n * (P n * recip b * recip (n-b)) =
      (P b * recip b) * (P (n-b) * recip (n-b)) * (P n * recip n) by grind,
      h₁,h₂,h₃,Rat.one_mul,Rat.one_mul]
  have he : (q (h*(n-a-(b-h))) * (recip h * recip (n-a-(b-h))) * interFactor n a b h) *
      (P n * recip b * recip (n-b)) =
      q (h*(n-a-(b-h))) * (P a * recip h * recip (a-h)) *
        (P (n-a) * recip (b-h) * recip (n-a-(b-h))) := by
    conv => rhs; rw [← Rat.mul_one (q _ * _ * _),← ht]
    unfold interFactor
    grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hh <;>
    rw [hx,scaled x,numerator ha hb ar br,he] <;> exact Rat.le_refl


/-- Rational form of the lift-weighted, coset-weighted flag count.
The last factor is retained at fixed flag gap. -/
theorem flag {n a b c : Nat} (ha : a ≤ n) (hb : b ≤ c) (z : Nat) :
    ((Flags.gauss n a * Flags.gauss c b * 2^z : Nat) : Rat) *
    q (a*(n-a)+b*(c-b)+z) = flagFactor n b c a * recip (c-b) := by
  rw [Rat.natCast_mul,Rat.natCast_mul,q_add,q_add]
  have h := q_clear z
  have hh : flagFactor n b c a * recip (c-b) =
      ((Flags.gauss n a : Rat) * q (a*(n-a))) * ((Flags.gauss c b : Rat) * q (b*(c-b))) := by
    rw [scaled ha,scaled hb,flagFactor]
    grind
  rw [hh]
  grind

def incl (n t a : Nat) : Rat := (Flags.gauss (n-t) a : Rat) / (Flags.gauss n a : Rat)

def supCount (n t a b : Nat) : Rat := (Flags.gauss n t : Rat) * incl n t a * incl n t b

theorem inclusion {n t a : Nat} (ht : t ≤ n) (ha : a ≤ n-t) :
    incl n t a = q (a*t) * ratio (n-t) n * ratio (n-a) (n-t-a) := by
  have hn : a ≤ n := by omega
  have hh : 0 < (Flags.gauss n a : Rat) * q (a*(n-a)) :=
    Rat.mul_pos (positive hn) (q_pos _)
  have hx : incl n t a * ((Flags.gauss n a : Rat) * q (a*(n-a))) =
      P (n-t) * recip a * recip (n-t-a) * q (a*t) := by
    rw [incl,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (positive hn)),
      show a*(n-a)=a*(n-t-a)+a*t by rw [← Nat.mul_add,show n-t-a+t=n-a by omega],
      q_add,← Rat.mul_assoc,scaled ha]
  have he : q (a*t) * ratio (n-t) n * ratio (n-a) (n-t-a) * (P n * recip a * recip (n-a)) =
      P (n-t) * recip a * recip (n-t-a) * q (a*t) := by
    conv => rhs; rw [← Rat.mul_one (_ * q _),← P_cancel n,← Rat.mul_one (_ * q _),← P_cancel (n-a)]
    unfold ratio
    grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hh <;>
    rw [hx,scaled hn,he] <;> exact Rat.le_refl

theorem superspace {n t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ n-t) :
    supCount n t a b * q (t*(n-t)) =
      q (t*(a+b)) * recip t * ratio (n-t) n * ratio (n-a) (n-t-a) * ratio (n-b) (n-t-b) := by
  have he : P n * recip t * recip (n-t) * ratio (n-t) n = recip t := by
    unfold ratio
    have := P_cancel n
    have := P_cancel (n-t)
    grind
  have hh : (Flags.gauss n t : Rat) * q (t*(n-t)) * ratio (n-t) n = recip t :=
    by rw [scaled ht,he]
  rw [supCount,inclusion ht ha,inclusion ht hb, Nat.mul_add,Nat.mul_comm t a,Nat.mul_comm t b,
    q_add,← hh]
  grind


open Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.OrderTypes Dicyclic.Types
open Lean.Grind Dicyclic.Flags

/-- Exact conditional probability in the actual finite incidence model. -/
theorem conditional {A : Type} [IntModule A] (d : Domain A) {E V T : A → Prop}
    (e : Base E) (v : Base V) (t : Base T) (ev : ∀ x, E x → V x)
    (vt : ∀ x, V x → T x) (wt : ∀ x, T x → W x) {r a b h : Nat}
    (ha : h ≤ a) (hb : h ≤ b) (ar : a ≤ r) (br : b-h ≤ r-a)
    (sv : sz d V = 2^a * sz d E) (st : sz d T = 2^r * sz d E) :
    (sz (predicates d) (fun U => Flags.subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E) : Rat) /
      (sz (predicates d) (Flags.subs d E T (2^b * sz d E)) : Rat) =
    q (h*(r-a-(b-h))) * (recip h * recip (r-a-(b-h))) * interFactor r a b h := by
  rw [Flags.intersection_count d e v t ev vt wt ha hb ar br sv st,
    Flags.subspace_count d e t wt (fun x hx => vt _ (ev x hx)) (by omega : b ≤ r) st]
  exact intersection ha hb ar br


end Dicyclic.GaussianProducts

end
section -- MomentLaw

/-!
Moment determinacy for the binary Gaussian coefficients. Interpolate
the point indicators by taking coefficients of the finite Newton
polynomials. The residual is controlled by one higher Gaussian moment.
All expectations are finite rational expectations and real limits are
represented by Cauchy sequences and their lower cuts.
-/
namespace Dicyclic.MomentLaw
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton

def prev (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => f k

def point (n k : Nat) : Rat := if n = k then 1 else 0

/-- Coefficient of z^k in the product of (z - 2^j) for j < t. -/
def basis : Nat → Nat → Rat
  | 0 => point 0
  | t+1 => fun k => prev (basis t) k - 2^t * basis t k

/-- Newton series through t-1, coefficient of z^k. -/
def poly (n : Nat) : Nat → Nat → Rat
  | 0 => fun _ => 0
  | t+1 => fun k => poly n t k + g n t * basis t k

theorem poly_next (n t k : Nat) : poly n (t+1) k = poly n t k + g n t * basis t k := rfl

theorem prev_poly (n t k : Nat) :
    prev (poly n (t+1)) k = prev (poly n t) k + g n t * prev (basis t) k := by
  cases k <;> simp only [prev, poly] <;> grind

theorem poly_step (n t k : Nat) :
    poly (n+1) (t+1) k = prev (poly n t) k + 2^t * g n t * basis t k := by
  induction t with
  | zero =>
    have e : (g n 0 : Rat) = 1 := by cases n <;> rfl
    rw [poly_next, g, e, Rat.pow_zero]
    have e' : prev (poly n 0) k = 0 := by cases k <;> rfl
    rw [e',poly];grind
  | succ t ih =>
    rw [poly_next,ih,prev_poly,g,basis]
    grind

theorem interpolate_step (n t k : Nat) :
    poly (n+1) (t+1) k = prev (poly n (t+1)) k - g n t * basis (t+1) k := by
  rw [poly_step,prev_poly,basis]
  grind

theorem poly_zero (t k : Nat) : poly 0 (t+1) k = point 0 k := by
  induction t with
  | zero => rw [poly,poly,g,basis];grind
  | succ t ih => rw [poly_next,ih,g];grind

def majorant (t : Nat) : Rat := (2:Rat)^(Bounds.tri t)

theorem pow_ge (t : Nat) : 1 ≤ (2:Rat)^t := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ 2^t from Nat.two_pow_pos _)
  rw [Rat.natCast_ofNat,Rat.natCast_pow,Rat.natCast_ofNat] at h
  exact h

theorem pow_nn (t : Nat) : 0 ≤ (2:Rat)^t :=
  Rat.le_trans (by decide +kernel) (pow_ge _)

theorem majorant_next (t : Nat) : majorant (t+1) = majorant t * 2^t * 2 := by
  have e : Bounds.tri (t+1) = Bounds.tri t + (t+1) := by
    unfold Bounds.tri
    rw [show (t+1)*(t+1+1)=t*(t+1)+(t+1)*2 by
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one];omega,
      Nat.add_mul_div_right _ _ (by decide)]
  unfold majorant
  rw [e,Lean.Grind.Semiring.pow_add,Rat.pow_succ,Rat.mul_assoc]

theorem g_nn (n t : Nat) : 0 ≤ (g n t : Rat) := by
  induction n generalizing t with
  | zero => cases t <;> rw [g] <;> decide +kernel
  | succ n ih =>
    cases t with
    | zero => rw [g];decide +kernel
    | succ t =>
      rw [g]
      exact Rat.add_nonneg (Rat.mul_nonneg (pow_nn _) (ih _)) (ih _)

theorem abs_basis (t k : Nat) : Close (basis t k) 0 (majorant t) := by
  induction t generalizing k with
  | zero =>
    have h : majorant 0 = 1 := by decide +kernel
    rw [h,basis]
    unfold Close point;split <;> grind
  | succ t ih =>
    have hn : 0 ≤ majorant t := pow_nn _
    have h1 : Close (prev (basis t) k) 0 (majorant t) := by
      cases k with
      | zero => rw [prev]; unfold Close;grind
      | succ k => exact ih k
    have h2 := (ih k).scale (pow_nn t)
    have h3 := Rat.mul_le_mul_of_nonneg_right (pow_ge t) hn
    rw [basis,majorant_next]
    unfold Close at *
    grind

theorem point_prev (n k : Nat) : point (n+1) k = prev (point n) k := by
  cases k <;> simp [point,prev]

theorem remainder (n t k : Nat) :
    Close (point n k) (poly n t k) (majorant t * g n t) := by
  cases t with
  | zero =>
    have e : (g n 0 : Rat) = 1 := by cases n <;> rfl
    rw [poly,e,show majorant 0 = 1 by decide +kernel]
    unfold Close point;split <;> grind
  | succ t =>
    induction n generalizing k with
    | zero => rw [poly_zero,g];unfold Close;grind
    | succ n ih =>
      have hn := Rat.mul_nonneg (show 0 ≤ majorant (t+1) from pow_nn _) (g_nn n (t+1))
      have h1 : Close (prev (point n) k) (prev (poly n (t+1)) k) (majorant (t+1)*g n (t+1)) := by
        cases k with
        | zero => rw [prev,prev];unfold Close;grind
        | succ k => exact ih k
      have h2 := (abs_basis (t+1) k).scale (g_nn n t)
      have h3 := Rat.mul_le_mul_of_nonneg_right (pow_ge (t+1)) hn
      rw [point_prev,interpolate_step,g]
      unfold Close at *
      grind


/-- Rational finite laws. Total mass one is unnecessary for uniqueness. -/
structure Law where
  radius : Nat
  w : Nat → Rat
  positive : ∀ i, 0 ≤ w i

namespace Law
variable (μ : Law)

def E (f : Nat → Rat) := sum (unsigned μ.radius) (fun i => μ.w i * f i)
def M (t : Nat) := μ.E (fun i => g i t)
def prob (k : Nat) := μ.E (fun i => point i k)
def approximation (t k : Nat) := μ.E (fun i => poly i t k)

theorem E_add (f h : Nat → Rat) : μ.E (fun i => f i + h i) = μ.E f + μ.E h := by
  simp only [E,Rat.mul_add,sum_add]

theorem E_mul (f : Nat → Rat) (c : Rat) : μ.E (fun i => f i * c) = μ.E f * c := by
  simp only [E,← Rat.mul_assoc,sum_right]

theorem E_mono {f h : Nat → Rat} (hf : ∀ i, f i ≤ h i) : μ.E f ≤ μ.E h :=
  sum_mono _ (fun i _ => Rat.mul_le_mul_of_nonneg_left (hf i) (μ.positive i))

theorem M_nn (t : Nat) : 0 ≤ μ.M t :=
  sum_nonneg _ fun i _ => Rat.mul_nonneg (μ.positive i) (g_nn i t)

theorem expected_error (t k : Nat) :
    Close (μ.prob k) (μ.approximation t k) (μ.M t * majorant t) := by
  unfold Close prob approximation M
  constructor
  · rw [← E_mul,← E_add]
    exact μ.E_mono (fun i => by rw [Rat.mul_comm _ (majorant t)]; exact (remainder i t k).1)
  · rw [← E_mul,← E_add]
    exact μ.E_mono (fun i => by rw [Rat.mul_comm _ (majorant t)]; exact (remainder i t k).2)

theorem approximation_step (t k : Nat) :
    μ.approximation (t+1) k = μ.approximation t k + μ.M t * basis t k := by
  unfold approximation M
  rw [← E_mul,← E_add]
  rfl

theorem approximation_zero (k : Nat) : μ.approximation 0 k = 0 := by
  unfold approximation E
  simp only [poly,Rat.mul_zero]
  induction unsigned μ.radius with
  | nil => rfl
  | cons a xs ih => rw [sum,Rat.zero_add,ih]

theorem coordinates (k : Nat) :
    μ.prob k = if k ≤ μ.radius then μ.w k else 0 := by
  unfold prob E point
  induction μ.radius with
  | zero =>
    rw [unsigned,sum,sum]
    dsimp only
    by_cases h : k=0
    · subst k;simp only [↓reduceIte,Rat.mul_one,Rat.add_zero,Nat.le_refl]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),Rat.mul_zero,Rat.add_zero]
  | succ n ih =>
    rw [unsigned,sum,ih]
    dsimp only
    by_cases h : k=n+1
    · subst k;rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left (by omega),Rat.mul_one,Rat.add_zero]
    · rw [ite_eq_right (by omega),Rat.mul_zero,Rat.zero_add]
      split <;> split <;> first | rfl | omega

end Law

def Together (f h : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε

def Matched (μ ν : Nat → Law) := ∀ t, Together (fun n => (μ n).M t) (fun n => (ν n).M t)

theorem Together.add {f g h k : Nat → Rat} (hf : Together f g) (hh : Together h k) :
    Together (fun n => f n + h n) (fun n => g n + k n) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/2) (by grind)
  obtain ⟨M,hM⟩ := hh (ε/2) (by grind)
  refine ⟨N+M,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  unfold Close at *;grind

theorem Together.mul {f g : Nat → Rat} (hf : Together f g) (c : Rat) :
    Together (fun n => f n*c) (fun n => g n*c) := by
  intro ε he
  cases (Rat.le_total : 0 ≤ c ∨ c ≤ 0) with
  | inl hc =>
    have hp : 0 < c+1 := by grind
    obtain ⟨N,hN⟩ := hf (ε/(c+1)) ((Rat.lt_div_iff hp).mpr (by grind))
    refine ⟨N,fun n hn => ?_⟩
    have h := (hN n hn).scale hc
    have hg := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
    have hb : 0 < ε/(c+1) := (Rat.lt_div_iff hp).mpr (by grind)
    unfold Close at *;grind
  | inr hc =>
    have hp : 0 < 1-c := by grind
    obtain ⟨N,hN⟩ := hf (ε/(1-c)) ((Rat.lt_div_iff hp).mpr (by grind))
    refine ⟨N,fun n hn => ?_⟩
    have h := (hN n hn).scale (show 0 ≤ -c by grind)
    have hg := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
    have hb : 0 < ε/(1-c) := (Rat.lt_div_iff hp).mpr (by grind)
    unfold Close at *;grind

theorem approximations {μ ν : Nat → Law} (h : Matched μ ν) (t k : Nat) :
    Together (fun n => (μ n).approximation t k) (fun n => (ν n).approximation t k) := by
  induction t with
  | zero =>
    simp only [Law.approximation_zero]
    exact fun _ he => ⟨0,fun _ _ => by unfold Close; grind⟩
  | succ t ih =>
    simp only [Law.approximation_step]
    exact ih.add ((h t).mul (basis t k))


/-- Lemma 5.1 with the exponent rounded toward zero in the
positive power used to clear the inequality. -/
def Growth (μ : Nat → Law) :=
  ∃ (K : Rat) (D : Nat), 0 < K ∧
    ∀ n t, (μ n).M t * (2:Rat)^(3*t*t/4) ≤ K * (2:Rat)^(D*(t+1))

def Small (μ : Nat → Law) :=
  ∀ ε : Rat, 0 < ε → ∃ T : Nat, ∀ t, T ≤ t → ∀ n, (μ n).M t * majorant t ≤ ε

theorem power_mono {i j : Nat} (h : i ≤ j) : (2:Rat)^i ≤ 2^j := by
  have he := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  rw [Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_ofNat] at he
  exact he

theorem room {D t : Nat} (ht : 8*D+8 ≤ t) :
    Bounds.tri t + t + D*(t+1) ≤ 3*t*t/4 := by
  have h := Nat.mul_le_mul_right t ht
  have h1 : D ≤ D*t := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ t by omega)
    simpa only [Nat.mul_one] using hh
  unfold Bounds.tri
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_assoc 3]
  rw [Nat.add_mul,Nat.mul_assoc 8] at h
  omega

theorem decays {μ : Nat → Law} (h : Growth μ) : Small μ := by
  obtain ⟨K,D,hK,hu⟩ := h
  intro ε he
  obtain ⟨L,hL⟩ := q_small (ε/K) ((Rat.lt_div_iff hK).mpr (by grind))
  refine ⟨L+8*D+8,fun t ht n => ?_⟩
  have h1 := (Rat.lt_div_iff hK).mp (hL t (by omega))
  have h2 := power_mono (room (t := t) (D := D) (by omega))
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 ((μ n).M_nn t)
  have h4 := Rat.le_trans h3 (hu n t)
  rw [Lean.Grind.Semiring.pow_add,Lean.Grind.Semiring.pow_add,Rat.mul_assoc,
    ← Rat.mul_assoc ((μ n).M t), ← Rat.mul_assoc] at h4
  have hp {a : Nat} : 0 < (2:Rat)^a := Rat.pow_pos (by decide +kernel)
  have h5 := Rat.le_of_mul_le_mul_right h4 hp
  have h6 := q_clear t
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at h6
  have h7 := Rat.mul_le_mul_of_nonneg_right h5 (q_nn t)
  rw [Rat.mul_assoc, h6, Rat.mul_one] at h7
  have h8 := Rat.mul_nonneg (q_nn t) (Rat.le_of_lt hK)
  unfold majorant
  grind

/-- Quantitative coefficient inversion. No interchange of infinite sums. -/
theorem coefficients {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Small μ) (hb : Small ν)
    (k : Nat) : Together (fun n => (μ n).prob k) (fun n => (ν n).prob k) := by
  intro ε he
  have hx : 0 < ε/3 := by grind
  obtain ⟨A,hA⟩ := ha _ hx
  obtain ⟨B,hB⟩ := hb _ hx
  let t := A+B
  obtain ⟨N,hN⟩ := approximations hm t k _ hx
  refine ⟨N,fun n hn => ?_⟩
  have h1 := ((μ n).expected_error t k).enlarge (hA t (by unfold t;omega) n)
  have h2 := ((ν n).expected_error t k).enlarge (hB t (by unfold t;omega) n)
  exact ((h1.trans (hN n hn)).trans h2.symm).enlarge (by grind)

theorem probabilities {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Growth μ) (hb : Growth ν)
    (k : Nat) : Together (fun n => (μ n).prob k) (fun n => (ν n).prob k) :=
  coefficients hm (decays ha) (decays hb) k

/-- A real limit represented by its open rational lower cut. -/
def cut (v : Nat → Rat) (x : Rat) :=
  ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n

theorem Together.cut_eq {f g : Nat → Rat} (h : Together f g) : cut f = cut g := by
  have one {a b : Nat → Rat} (h : Together a b) (x : Rat) (hx : cut a x) : cut b x := by
    obtain ⟨ε,he,N,hN⟩ := hx
    obtain ⟨M,hM⟩ := h (ε/2) (by grind)
    refine ⟨ε/2,by grind,N+M,fun n hn => ?_⟩
    have := hN n (by omega)
    have := (hM n (by omega)).1
    grind
  have hg : Together g f := by
    intro ε he
    obtain ⟨N,hN⟩ := h ε he
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  exact funext fun x => propext ⟨one h x,one hg x⟩

theorem law_eq {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Growth μ) (hb : Growth ν) :
    (fun k => cut (fun n => (μ n).prob k)) = fun k => cut (fun n => (ν n).prob k) :=
  funext fun k => (probabilities hm ha hb k).cut_eq


/-- Cauchy condition for the finite approximants of a moment. -/
def Regular (f : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε

theorem same_moment {f h : Nat → Rat} (hf : Regular f) (hh : Regular h)
    (hc : cut f = cut h) : Together f h := by
  have side {u v : Nat → Rat} {n : Nat} {ε : Rat} (he : 0 < ε)
      (hu : ∀ i, n ≤ i → Close (u i) (u n) (ε/4))
      (hv : ∀ i, n ≤ i → Close (v i) (v n) (ε/4))
      (hc : cut u = cut v) : u n ≤ v n + ε := by
    have hx : cut u (u n - ε/2) := by
      refine ⟨ε/8,by grind,n,fun i hi => ?_⟩
      have := (hu i hi).2
      grind
    rw [hc] at hx
    obtain ⟨δ,hd,N,hN⟩ := hx
    have h1 := (hv (N+n) (by omega)).1
    have h2 := hN (N+n) (by omega)
    grind
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/4) (by grind)
  obtain ⟨M,hM⟩ := hh (ε/4) (by grind)
  refine ⟨N+M,fun n hn => ?_⟩
  have h1 (i : Nat) (hi : n ≤ i) := hN i n (by omega) (by omega)
  have h2 (i : Nat) (hi : n ≤ i) := hM i n (by omega) (by omega)
  exact ⟨side he h1 h2 hc, side he h2 h1 hc.symm⟩

theorem regular_points {μ : Nat → Law} (hg : Growth μ) (hr : ∀ t, Regular (fun n => (μ n).M t))
    (k : Nat) : Regular (fun n => (μ n).prob k) := by
  have step (t : Nat) : Regular (fun n => (μ n).approximation t k) := by
    induction t with
    | zero =>
      simp only [Law.approximation_zero]
      exact fun _ he => ⟨0,fun _ _ _ _ => by unfold Close;grind⟩
    | succ t ih =>
      intro ε he
      obtain ⟨N,hN⟩ := ih (ε/2) (by grind)
      let A := majorant t
      have ha : 0 < A := Rat.pow_pos (by decide +kernel)
      obtain ⟨M,hM⟩ := hr t (ε/2/A) ((Rat.lt_div_iff ha).mpr (by grind))
      refine ⟨N+M,fun i j hi hj => ?_⟩
      have ho := hN i j (by omega) (by omega)
      have hh := hM i j (by omega) (by omega)
      have hb : Close (basis t k) 0 A := abs_basis t k
      dsimp only at ho hh ⊢
      rw [Law.approximation_step,Law.approximation_step]
      have hd := Rat.div_mul_cancel (a := ε/2) (Rat.ne_of_gt ha)
      have hx := Rat.mul_le_mul_of_nonneg_right hb.1
        (show 0 ≤ ε/2/A from Rat.le_of_lt ((Rat.lt_div_iff ha).mpr (by grind)))
      have hy := Rat.mul_le_mul_of_nonneg_right hb.2
        (show 0 ≤ ε/2/A from Rat.le_of_lt ((Rat.lt_div_iff ha).mpr (by grind)))
      unfold Close at *
      cases (Rat.le_total : 0 ≤ basis t k ∨ basis t k ≤ 0) with
      | inl h =>
        have h1 := Rat.mul_le_mul_of_nonneg_right hh.1 h
        have h2 := Rat.mul_le_mul_of_nonneg_right hh.2 h
        grind
      | inr h =>
        have h1 := Rat.mul_le_mul_of_nonneg_right hh.1 (show 0 ≤ -basis t k by grind)
        have h2 := Rat.mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ -basis t k by grind)
        grind
  intro ε he
  obtain ⟨T,hT⟩ := decays hg (ε/3) (by grind)
  obtain ⟨N,hN⟩ := step T (ε/3) (by grind)
  refine ⟨N,fun i j hi hj => ?_⟩
  have h1 := ((μ i).expected_error T k).enlarge (hT T (Nat.le_refl _) i)
  have h2 := ((μ j).expected_error T k).enlarge (hT T (Nat.le_refl _) j)
  exact ((h1.trans (hN i j hi hj)).trans h2.symm).enlarge (by grind)

/-- Moment determinacy including existence and equality of every
coordinate limit. No Cauchy hypothesis on the coordinates is required. -/
theorem uniqueness {μ ν : Nat → Law} (ha : Growth μ) (hb : Growth ν)
    (ma : ∀ t, Regular (fun n => (μ n).M t))
    (mb : ∀ t, Regular (fun n => (ν n).M t))
    (equal : ∀ t, cut (fun n => (μ n).M t) = cut (fun n => (ν n).M t)) :
    ∀ k, Regular (fun n => (μ n).prob k) ∧ Regular (fun n => (ν n).prob k) ∧
      cut (fun n => (μ n).prob k) = cut (fun n => (ν n).prob k) := by
  have hm : Matched μ ν := fun t => same_moment (ma t) (mb t) (equal t)
  exact fun k => ⟨regular_points ha ma k,regular_points hb mb k,(probabilities hm ha hb k).cut_eq⟩

end Dicyclic.MomentLaw

end
section -- IntersectionLimit

/-!
The Gaussian intersection law at fixed dimension excess. This module
works directly with the rational quotient of the binary incidence counts.
All estimates are uniform over tests with values in [0,1], including
the powers q^(th) in the Gaussian moment formula.
-/
namespace Dicyclic.IntersectionLimit

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentLaw

def H (x : Int) (j : Nat) := j + x.toNat

def K (x : Int) (j : Nat) := j + (-x).toNat

theorem weight (x : Int) (j : Nat) :
    piTerm x.natAbs j = q (H x j * K x j) * (recip (H x j) * recip (K x j)) := by
  by_cases hx : 0 ≤ x
  · have hh : H x j = j+x.natAbs := by unfold H;omega
    have hk : K x j = j := by unfold K;omega
    rw [hh,hk,Nat.mul_comm,Rat.mul_comm (recip _),piTerm]
  · rw [show H x j = j by unfold H;omega, show K x j = j+x.natAbs by unfold K;omega]
    rfl

/-- Ambient dimension, dimensions of the two subspaces, dimension
excess and a common lower bound on all dimensions and codimensions. -/
structure Range (n a b : Nat) (x : Int) (N : Nat) : Prop where
  ar : a ≤ n
  br : b ≤ n
  excess : (a:Int) + b - n = x
  lowA : N ≤ a
  lowB : N ≤ b
  coA : N ≤ n-a
  coB : N ≤ n-b

variable {n a b j L N : Nat} {x : Int}

theorem Range.indices (d : Range n a b x N) (j : Nat) :
    N-j ≤ a-H x j ∧ N-j ≤ b-H x j ∧
    (j ≤ N → H x j ≤ a ∧ H x j ≤ b) := by
  rcases d with ⟨_,_,_,_,_,_,_⟩
  unfold H
  omega

theorem Range.inter (d : Range n a b x N) (_ha : H x j ≤ a) (hb : H x j ≤ b) :
    b-H x j ≤ n-a ∧ n-a-(b-H x j) = K x j := by
  rcases d with ⟨_,_,_,_,_,_,_⟩
  unfold H K at *
  omega

theorem Range.norm (d : Range n a b x N) (ha : H x j ≤ a) (hb : H x j ≤ b) :
    chance n a b (H x j) = piTerm x.natAbs j * interFactor n a b (H x j) := by
  rw [intersection ha hb d.ar (d.inter ha hb).1,(d.inter ha hb).2,weight]


variable {n a b j L N : Nat} {x : Int}

def bias (n a b : Nat) (x : Int) (j : Nat) : Rat :=
  if H x j ≤ a ∧ H x j ≤ b then interFactor n a b (H x j) else 0

theorem Range.bias_close (d : Range n a b x N) (hL : N ≤ L) (j : Nat) :
    Close (bias n a b x j) (P L) (340 * q (N-j)) := by
  unfold bias
  split
  next =>
    have ha := d.indices j
    have hn : N ≤ n := Nat.le_trans d.lowA d.ar
    have e := joint_close (q_mono (Nat.le_trans (Nat.sub_le N j) d.lowA)) (q_mono ha.1)
      (q_mono (Nat.le_trans (Nat.sub_le N j) d.lowB)) (q_mono ha.2.1)
      (q_mono (Nat.le_trans (Nat.sub_le N j) d.coA))
      (q_mono (Nat.le_trans (Nat.sub_le N j) hn))
      (q_mono (Nat.le_trans (Nat.sub_le N j) d.coB))
      (q_mono (Nat.le_trans (Nat.sub_le N j) hL))
    have h := e.scale (P_unit L).1
    have he : P L * (ratio a (a-H x j) * (ratio b (b-H x j) *
         (ratio (n-a) n * ratio (n-b) L))) = interFactor n a b (H x j) := by
      conv => rhs; rw [← Rat.mul_one (interFactor _ _ _ _),← P_cancel L]
      unfold ratio interFactor
      grind
    rw [he,Rat.mul_one] at h
    apply h.enlarge
    have := Rat.mul_le_mul_of_nonneg_right (P_unit L).2 (q_nn (N-j))
    grind
  next h =>
    rw [show N-j=0 by have := d.indices j;omega,q_zero]
    have := P_unit L
    unfold Close
    grind

theorem pi_shift_bound (d j N : Nat) :
    piTerm d j * q (N-j) ≤ 32*q N*q j := by
  have h1 := q_mono (Nat.mul_le_mul_left j (Nat.le_add_right j d))
  have h2 : q (j*j) ≤ 2*(q j*q j) := square_geom _
  have h3 : q j * q (N-j) ≤ q N := by rw [← q_add];exact q_mono (by omega)
  have h4 : piTerm d j ≤ 32*(q j*q j) := by have := pi_le d j;grind
  have h5 := Rat.mul_le_mul_of_nonneg_right h4 (q_nn (N-j))
  have h6 := Rat.mul_le_mul_of_nonneg_right h3 (q_nn j)
  grind

def term (n a b : Nat) (x : Int) (j : Nat) : Rat :=
  if H x j ≤ a ∧ H x j ≤ b then chance n a b (H x j) else 0

theorem Range.term_eq (d : Range n a b x N) (j : Nat) :
    term n a b x j = piTerm x.natAbs j * bias n a b x j := by
  unfold term bias
  split
  next h => exact d.norm h.1 h.2
  next => rw [Rat.mul_zero]

theorem Range.term_close (d : Range n a b x N) (hL : N ≤ L) (j : Nat) :
    Close (term n a b x j) (P L * piTerm x.natAbs j) (10880*q N*q j) := by
  rw [d.term_eq,Rat.mul_comm (P L)]
  apply ((d.bias_close hL j).scale (pi_nn _ _)).enlarge
  have := pi_shift_bound x.natAbs j N
  grind


variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}

def UnitTest (f : Nat → Rat) := ∀ h, 0 ≤ f h ∧ f h ≤ 1

def finite (n a b : Nat) (x : Int) (f : Nat → Rat) :=
  sum (unsigned n) (fun j => term n a b x j * f (H x j))

def limitSum (x : Int) (f : Nat → Rat) (L : Nat) :=
  P L * sum (unsigned L) (fun j => piTerm x.natAbs j * f (H x j))

theorem Range.test_close (d : Range n a b x N) (hL : N ≤ L) (hf : UnitTest f) (j : Nat) :
    Close (term n a b x j * f (H x j)) (P L * (piTerm x.natAbs j * f (H x j)))
      (10880*q N*q j) := by
  rw [← Rat.mul_assoc,Rat.mul_comm _ (f _),Rat.mul_comm (_ * _) (f _)]
  apply ((d.term_close hL j).scale (hf _).1).enlarge
  have h := Rat.mul_le_mul_of_nonneg_right (hf (H x j)).2
      (Rat.mul_nonneg (q_nn N) (q_nn j))
  grind

theorem Range.stable (d : Range n a b x N) (hL : n ≤ L) (f : Nat → Rat) :
    sum (unsigned L) (fun j => term n a b x j * f (H x j)) = finite n a b x f := by
  induction hL with
  | refl => rfl
  | @step L h ih =>
    rw [unsigned,sum,ih]
    have hx : ¬(H x (L+1) ≤ a ∧ H x (L+1) ≤ b) := by
      have := d.ar
      have he : n ≤ L := h
      unfold H
      omega
    rw [term,ite_eq_right hx,Rat.zero_mul,Rat.zero_add]

theorem summed {u v e : Nat → Rat} (h : ∀ j, Close (u j) (v j) (e j)) (L : Nat) :
    Close (sum (unsigned L) u) (sum (unsigned L) v) (sum (unsigned L) e) := by
  constructor
  · rw [← sum_add]
    exact sum_mono _ fun j _ => (h j).1
  · rw [← sum_add]
    exact sum_mono _ fun j _ => (h j).2

/-- Uniform variation bound for the intersection of an a-space with a
uniform b-space in dimension n. The test may vary with all dimensions. -/
theorem Range.variation (d : Range n a b x N) (hL : n ≤ L) (hf : UnitTest f) :
    Close (finite n a b x f) (limitSum x f L) (21760*q N) := by
  have he := summed
    (u := fun j => term n a b x j * f (H x j))
    (v := fun j => P L * (piTerm x.natAbs j * f (H x j)))
    (e := fun j => 10880*q N*q j)
    (d.test_close (Nat.le_trans d.lowA (Nat.le_trans d.ar hL)) hf) L
  rw [d.stable hL,sum_left,sum_left] at he
  apply he.enlarge
  have hb : sum (unsigned L) q ≤ 2 := by have := Gu L;have := q_nn L;grind
  have := Rat.mul_le_mul_of_nonneg_left hb (q_nn N)
  grind


variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}

/-- Probability for a given intersection dimension, with impossible
dimensions set to zero before forming the quotient. -/
def atom (n a b h : Nat) : Rat :=
  if h ≤ a ∧ h ≤ b ∧ b-h ≤ n-a then chance n a b h else 0

def expect (n a b : Nat) (f : Nat → Rat) :=
  sum (unsigned n) (fun h => atom n a b h * f h)

theorem Range.atom_eq (d : Range n a b x N) (j : Nat) :
    atom n a b (H x j) = term n a b x j := by
  unfold atom term
  by_cases h : H x j ≤ a ∧ H x j ≤ b
  · rw [ite_eq_left ⟨h.1,h.2,(d.inter h.1 h.2).1⟩,ite_eq_left h]
  rw [ite_eq_right (fun p => h ⟨p.1,p.2.1⟩),ite_eq_right h]

private theorem reindex (g : Nat → Rat) (n s : Nat) (lo : ∀ h, h < s → g h = 0)
    (hi : ∀ h, n < h → g h = 0) :
    sum (unsigned n) g = sum (unsigned n) (fun j => g (j+s)) := by
  have hb : sum (unsigned s) g = g s := by
    induction s with
    | zero => rw [unsigned,sum,sum,Rat.add_zero]
    | succ s ih =>
      rw [unsigned,sum,ih (fun h hh => lo h (by omega)),lo s (by omega),Rat.add_zero]
  have he (k : Nat) : sum (unsigned (k+s)) g = sum (unsigned k) (fun j => g (j+s)) := by
    induction k with
    | zero => rw [Nat.zero_add,hb,unsigned,sum,sum,Rat.add_zero,Nat.zero_add]
    | succ k ih =>
      rw [show k+1+s=k+s+1 by omega,unsigned,sum,ih,unsigned,sum,show k+1+s=k+s+1 by omega]
  have hu (k : Nat) : sum (unsigned (n+k)) g = sum (unsigned n) g := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc,unsigned,sum,hi (n+k+1) (by omega),ih,Rat.zero_add]
  rw [← he,hu]

theorem Range.exact (d : Range n a b x N) (f : Nat → Rat) :
    expect n a b f = finite n a b x f := by
  have e (j : Nat) : term n a b x j * f (H x j) =
      atom n a b (j+x.toNat) * f (j+x.toNat) := by rw [← d.atom_eq];rfl
  simp only [expect,finite,e]
  apply reindex
  · intro h hh
    have hp : ¬(h ≤ a ∧ h ≤ b ∧ b-h ≤ n-a) := by
      have := d.excess;have := d.ar;omega
    rw [atom,ite_eq_right hp,Rat.zero_mul]
  · intro h hh
    rw [atom,ite_eq_right (by have := d.ar;omega),Rat.zero_mul]

theorem Range.estimate (d : Range n a b x N) (hL : n ≤ L) (hf : UnitTest f) :
    Close (expect n a b f) (limitSum x f L) (21760*q N) := by
  rw [d.exact]
  exact d.variation hL hf


variable {n a b j L N M : Nat} {x : Int} {f : Nat → Rat}

theorem canonical (x : Int) (N : Nat) :
    Range (2*N+x.natAbs) (N+x.toNat) (N+x.toNat) x N := by
  constructor <;> omega

theorem uniform_truncation (hf : UnitTest f) (hL : 2*N+x.natAbs ≤ L)
    (hM : 2*N+x.natAbs ≤ M) : Close (limitSum x f L) (limitSum x f M) (43520*q N) := by
  apply (((canonical x N).estimate hL hf).symm.trans ((canonical x N).estimate hM hf)).enlarge
  grind

theorem Range.uniform (d : Range n a b x N) (hf : UnitTest f)
    (hL : 2*N+x.natAbs ≤ L) : Close (expect n a b f) (limitSum x f L) (65280*q N) := by
  apply ((d.estimate (Nat.le_add_right n L) hf).trans
    (uniform_truncation hf (M := L) (by omega) hL)).enlarge
  grind

theorem regular (x : Int) (hf : UnitTest f) : Regular (limitSum x f) := by
  intro ε he
  obtain ⟨N,hN⟩ := q_small (ε/2048) (by grind)
  have hn := hN N (Nat.le_refl _)
  have := q_nn N
  exact ⟨2*N+x.natAbs,fun _ _ hi hj => (uniform_truncation hf hi hj).enlarge (by grind)⟩

/-- Both dimensions and both codimensions tend to infinity at fixed
excess. Finitely many initial terms may be arbitrary. -/
def Expanding (n a b : Nat → Nat) (x : Int) :=
  ∀ N, ∃ I, ∀ i, I ≤ i → Range (n i) (a i) (b i) x N

variable {r A B : Nat → Nat}

theorem Expanding.match_limit (d : Expanding r A B x) (hf : UnitTest f) :
    Together (fun i => expect (r i) (A i) (B i) f) (limitSum x f) := by
  intro ε he
  obtain ⟨N,hN⟩ := q_small (ε/2048) (by grind)
  obtain ⟨I,hI⟩ := d N
  have hn := hN N (Nat.le_refl _)
  have := q_nn N
  exact ⟨I+2*N+x.natAbs,fun i hi => ((hI i (by omega)).uniform hf (by omega)).enlarge (by grind)⟩

theorem Expanding.regular (d : Expanding r A B x) (hf : UnitTest f) :
    Regular (fun i => expect (r i) (A i) (B i) f) := by
  intro ε he
  obtain ⟨N,hN⟩ := q_small (ε/2048) (by grind)
  obtain ⟨I,hI⟩ := d N
  refine ⟨I,fun i j hi hj => ?_⟩
  let L := r i + r j
  have h1 := (hI i hi).estimate (Nat.le_add_right _ (r j)) hf
  have h2 := (hI j hj).estimate (Nat.le_add_left _ (r i)) hf
  apply (h1.trans h2.symm).enlarge
  have hn := hN N (Nat.le_refl _)
  have := q_nn N
  grind


variable {n a b L N : Nat} {x : Int} {f : Nat → Rat} {r A B : Nat → Nat}

theorem bounds (x : Int) (hf : UnitTest f) (L : Nat) :
    0 ≤ limitSum x f L ∧ limitSum x f L ≤ 1 + 32*q L := by
  constructor
  · exact Rat.mul_nonneg (P_unit L).1 (sum_nonneg _ fun j _ =>
      Rat.mul_nonneg (pi_nn _ _) (hf _).1)
  · apply Rat.le_trans _ (pi_normalized x.natAbs L).1
    apply Rat.mul_le_mul_of_nonneg_left _ (P_unit L).1
    apply sum_mono
    intro j _
    have h := Rat.mul_le_mul_of_nonneg_left (hf (H x j)).2 (pi_nn x.natAbs j)
    rwa [Rat.mul_one] at h

def powerTest (t h : Nat) : Rat := q (t*h)

theorem power_test (t : Nat) : UnitTest (powerTest t) :=
  fun _ => ⟨q_nn _,q_one _⟩

def R (x : Int) (t : Nat) := limitSum x (powerTest t)
def Rcut (x : Int) (t : Nat) := cut (R x t)

theorem formula (x : Int) (t L : Nat) :
    R x t L = P L * sum (unsigned L) (fun j =>
      q (H x j*K x j) * (recip (H x j) * recip (K x j)) * q (t*H x j)) := by
  simp only [R,limitSum,weight,powerTest]

theorem R_bounds (x : Int) (t : Nat) (y : Rat) :
    (y < 0 → Rcut x t y) ∧ (Rcut x t y → y < 1) := by
  constructor
  · intro hy
    refine ⟨-y/2,by grind,0,fun i _ => ?_⟩
    have h : 0 ≤ R x t i := (bounds x (power_test t) i).1
    grind
  · rintro ⟨ε,he,N,hN⟩
    obtain ⟨L,hL⟩ := q_small ε he
    have h := hN (L+N) (by omega)
    have h1 := hL (L+N) (by omega)
    have h2 : R x t (L+N) ≤ 1+32*q (L+N) := (bounds x (power_test t) _).2
    grind

theorem R_zero (x : Int) (y : Rat) : Rcut x 0 y ↔ y < 1 := by
  refine ⟨(R_bounds x 0 y).2,fun hy => ?_⟩
  obtain ⟨N,hN⟩ := q_small ((1-y)/2) (by grind)
  refine ⟨(1-y)/2,by grind,N,fun n hn => ?_⟩
  have h := hN n hn
  have h1 := (pi_normalized x.natAbs n).2
  simp only [R,limitSum,powerTest,Nat.zero_mul,q_zero,Rat.mul_one]
  unfold piSum at h1
  grind

theorem R_regular (x : Int) (t : Nat) : Regular (R x t) := regular x (power_test t)

/-- The finite Gaussian intersection average converges to the weighted
law R_t of §5 for every t, with the same quantitative estimate. -/
theorem Expanding.R_limit (d : Expanding r A B x) (t : Nat) :
    Regular (fun i => expect (r i) (A i) (B i) (powerTest t)) ∧
      cut (fun i => expect (r i) (A i) (B i) (powerTest t)) = Rcut x t :=
  ⟨d.regular (power_test _),(d.match_limit (power_test _)).cut_eq⟩

theorem Range.R_estimate (d : Range n a b x N) (hL : n ≤ L) (t : Nat) :
    Close (expect n a b (powerTest t)) (R x t L) (21760*q N) :=
  d.estimate hL (power_test _)


/-- After projection to S/D', j is the common dimension in E₀ and
d' = dim D'. The excess loses j and is independent of d'. -/
theorem projected_range {r t b b' j d' N : Nat} {x : Int}
    (hj : j ≤ d')
    (hx : (b:Int) + b' - r = x)
    (h1 : N+d' ≤ b) (h2 : N+d' ≤ b')
    (h3 : N+t+d'+b ≤ r) (h4 : N+t+b' ≤ r) :
    Range (r-t-d') (b-j) (b'-d') (x+t-j) N := by
  constructor <;> omega

def shifted (t j h : Nat) : Rat := q (t*(j+h))

theorem shift (n a b j t : Nat) :
    expect n a b (shifted t j) = q (t*j) * expect n a b (powerTest t) := by
  unfold expect
  rw [← sum_left]
  have he (h : Nat) : atom n a b h * shifted t j h =
      q (t*j) * (atom n a b h * powerTest t h) := by
    rw [shifted,Nat.mul_add,q_add,powerTest]
    grind
  simp only [he]

theorem Range.shifted_estimate {n a b N L : Nat} {x : Int}
    (d : Range n a b x N) (hL : n ≤ L) (j t : Nat) :
    Close (expect n a b (shifted t j)) (q (t*j) * R x t L) (21760*q N) := by
  rw [shift]
  apply ((d.R_estimate hL t).scale (q_nn _)).enlarge
  have := Rat.mul_le_mul_of_nonneg_right (q_one (t*j)) (q_nn N)
  grind

theorem projected_estimate {r t b b' j d' N L : Nat} {x : Int}
    (hj : j ≤ d') (hx : (b:Int) + b' - r = x)
    (h1 : N+d' ≤ b) (h2 : N+d' ≤ b')
    (h3 : N+t+d'+b ≤ r) (h4 : N+t+b' ≤ r) (hL : r-t-d' ≤ L) :
    Close (expect (r-t-d') (b-j) (b'-d') (shifted t j))
      (q (t*j) * R (x+t-j) t L) (21760*q N) :=
  (projected_range hj
    hx h1 h2 h3 h4).shifted_estimate hL j t


end Dicyclic.IntersectionLimit

end
section -- MixedChecksData

/-! Generated by code/MixedChecks.py from the following source files.
finite.py 7a13ddad6ae1a96766bdedbb2a6af8292ae82c072e8b33e87e4116faaadf3fcb
limits.py d22a3a2a837ec19c007493a814a62c0d9fa15f5435ae543b1a2f582826bb97ae
mixed.py e6db90f11e9c7894a49f8e719168b954cc7d5b1b0d84c760a9b9e0a973c23bf1
All values are unreduced integers or the numerator and denominator
of an exact fraction. No floating-point comparisons enter the data. -/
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

def samples : List Sample := [
  ⟨0, 0, 1, [1], 1, 1, some [1]⟩,
  ⟨0, 1, 3, [9], 3, 9, some [9]⟩,
  ⟨0, 2, 11, [121], 11, 121, some [121]⟩,
  ⟨0, 3, 51, [2601], 51, 2601, some [2601]⟩,
  ⟨0, 4, 307, [94249], 307, 94249, some [94249]⟩,
  ⟨0, 5, 2451, [6007401], 2451, 6007401, some [6007401]⟩,
  ⟨0, 6, 26387, [696273769], 26387, 696273769, none⟩,
  ⟨1, 0, 7, [49, 16], 7, 41, some [33, 16]⟩,
  ⟨1, 1, 27, [729, 224], 27, 617, some [505, 224]⟩,
  ⟨1, 2, 131, [17161, 5056], 131, 14633, some [12105, 5056]⟩,
  ⟨1, 3, 819, [670761, 191360], 819, 575081, some [479401, 191360]⟩,
  ⟨1, 4, 6739, [45414121, 12646144], 6739, 39091049, none⟩,
  ⟨1, 5, 74259, [5514399081, 1507667456], 74259, 4760565353, none⟩,
  ⟨1, 6, 1111187, [1234736548969, 333052140544], 1111187, 1068210478697, none⟩,
  ⟨2, 0, 75, [5625, 2976, 256], 75, 4329, some [3161, 2208, 256]⟩,
  ⟨2, 1, 387, [149769, 76608, 6144], 387, 116073, some [85449, 58176, 6144]⟩,
  ⟨2, 2, 2547, [6487209, 3228288, 249856], 2547, 5060457, none⟩,
  ⟨2, 3, 21843, [477116649, 232236288, 17498112], 21843, 374122089, none⟩,
  ⟨2, 4, 248595, [61799474025, 29560441344, 2187526144], 248595, 48659897961, none⟩,
  ⟨2, 5, 3812499, [14535148625001, 6859922936832, 500672495616], 3812499, 11480691528297, none⟩,
  ⟨2, 6, 79756179, [6361048088680041, 2971888523814912, 214875923021824], 79756179, 5036260769038953, none⟩,
  ⟨3, 0, 1347, [1814409, 1210944, 157696, 4096], 1347, 1316457, none⟩,
  ⟨3, 1, 9459, [89472681, 58396800, 7483392, 180224], 9459, 65413737, none⟩,
  ⟨3, 2, 85587, [7325134569, 4686479616, 589496320, 13828096], 85587, 5387718249, none⟩,
  ⟨3, 3, 1016595, [1033465394025, 650246177280, 80671997952, 1852571648], 1016595, 763983303273, none⟩,
  ⟨3, 4, 16115859, [259720911307881, 161221048697856, 19773051633664, 448852393984], 16115859, 192761938149993, none⟩,
  ⟨3, 5, 345705363, [119512198006961769, 73410026933913600, 8929189511036928, 200686620901376], 345705363, 88977274293416553, none⟩,
  ⟨4, 0, 42483, [1804805289, 1386622080, 230092800, 8601600, 65536], 42483, 1262774889, none⟩,
  ⟨4, 1, 411219, [169101065961, 127488211200, 20747059200, 781516800, 5505024], 411219, 118974153321, none⟩,
  ⟨4, 2, 5160723, [26633061882729, 19753190208000, 3171726458880, 118291169280, 818937856], 5160723, 18840870142569, none⟩,
  ⟨4, 3, 85457043, [7302906198303849, 5341167586206720, 847676532326400, 31452294021120, 214198910976], 85457043, 5189734573699689, none⟩,
  ⟨4, 4, 1895848851, [3594242865838020201, 2599173235924715520, 408927940037836800, 15074975023104000, 102054278201344], 1895848851, 2563789587070481001, none⟩,
  ⟨5, 0, 2441811, [5962440959721, 4999282239744, 946255626240, 46595112960, 495714304, 1048576], 2441811, 4059618783849, none⟩,
  ⟨5, 1, 32821011, [1077218763062121, 889555905778176, 166509571276800, 8025817743360, 88058363904, 171966464], 32821011, 737936389452393, none⟩,
  ⟨5, 2, 574703763, [330284415206360169, 268877024963011584, 49743844792074240, 2381106448957440, 26055263911936, 50348425216], 574703763, 227400980762030697, none⟩,
  ⟨5, 3, 13324082067, [177531162928150992489, 142781964189862348800, 26172864478193909760, 1242747193534709760, 13634496003833856, 26007704698880], 13324082067, 122768110535275098729, none⟩,
  ⟨6, 0, 262151955, [68723647510322025, 61193413341172224, 12698025418358784, 702478649917440, 10270062673920, 29859250176, 16777216], 262151955, 45999694839231081, none⟩,
  ⟨6, 1, 4921903251, [24225131612204369001, 21253719036540920832, 4352370502075416576, 241066428223979520, 3435234594914304, 10486145875968, 5435817984], 4921903251, 16294234115913134697, none⟩,
  ⟨6, 2, 120733834131, [14576658703971820525161, 12624192492532215662592, 2558978864732552822784, 140648967913781329920, 2002419442457247744, 6128572519415808, 3157069398016], 120733834131, 9852175873129892786793, none⟩,
  ⟨7, 0, 53622933651, [2875419013339548189801, 2662264703121034945536, 584442382013286580224, 36029219159732649984, 582091329937342464, 2413402169278464, 1849453182976, 268435456], 53622933651, 1898782820171359892073, none⟩,
  ⟨8, 0, 21172019534739, [448254411179369822027798121, 427018770250203140889200640, 97755416070941332655308800, 6310850992764688112025600, 116374175071077660622848, 526298824480401653760, 590056532213760000, 116366770176000, 4294967296], 21172019534739, 293631718625120727578620521, none⟩,
  ⟨7, 1, 1411032226707, [1991011944805714644063849, 1819621433666334326999040, 395435827359603672219648, 24019006287559237042176, 394187092166543671296, 1586670644483850240, 1291412645609472, 172872433664], 1411032226707, 1322016890984349152752233, none⟩]

def degrees : List Degree := [
  ⟨1, 0, 10, 23, 25, 10, 23, 25⟩,
  ⟨1, 1, 6, 1, 1, 6, 1, 1⟩,
  ⟨2, 0, 90, 21, 25, 90, 21, 25⟩,
  ⟨2, 1, 42, 59, 63, 42, 59, 63⟩,
  ⟨3, 0, 1476, 11671, 15129, 1476, 11671, 15129⟩,
  ⟨3, 1, 516, 1615, 1849, 516, 1615, 1849⟩,
  ⟨4, 0, 44466, 39866521, 54922921, 44466, 39866521, 54922921⟩,
  ⟨4, 1, 11442, 2968345, 3636649, 11442, 2968345, 3636649⟩,
  ⟨5, 0, 2497800, 7528094903, 10831605625, 2497800, 7528094903, 10831605625⟩,
  ⟨5, 1, 467208, 13901819, 18045909, 467208, 13901819, 18045909⟩,
  ⟨6, 0, 265124430, 146811761455969, 216947417848225, 265124430, 146811761455969, 216947417848225⟩,
  ⟨6, 1, 35793486, 26163646289513, 35588156667561, 35793486, 26163646289513, 35588156667561⟩,
  ⟨7, 0, 53924462388, 1490132292181048121, 2243709601724403289, 53924462388, 1490132292181048121, 2243709601724403289⟩,
  ⟨7, 1, 5223431988, 4977711995105555, 7017551886126963, 5223431988, 4977711995105555, 7017551886126963⟩,
  ⟨8, 0, 21231246377178, 101558000745605231615249, 154583615476143329848849, 21231246377178, 101558000745605231615249, 154583615476143329848849⟩,
  ⟨8, 1, 1470259069146, 658142273626409575775, 953113637745177429087, 1470259069146, 658142273626409575775, 953113637745177429087⟩]

end Dicyclic.MixedChecks

end
section -- LiftMaps

/-! The difference of two sections, in coordinates on its domain
and on W/(V+V'). Uniformity is proved for every matrix, followed by
the equality of the induced distributions of the codimension. -/

namespace Dicyclic.LiftMaps
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S U U' T P P' : A → Prop} {k c j r : Nat}

def coord (e : Basis S c) (a : A) :=
  if h : S a then Classical.choose ((e.range _).mp h) else zero c

theorem coord_map (e : Basis S c) (x : V c) : coord e (e.map x) = x := by
  rw [coord,dite_eq_left (e.mem _)]
  exact e.inj (Classical.choose_spec ((e.range _).mp (e.mem x)))

theorem map_coord (e : Basis S c) (a : A) (ha : S a) : e.map (coord e a) = a := by
  obtain ⟨x,rfl⟩ := (e.range _).mp ha
  rw [coord_map]

theorem coord_add (e : Basis S c) {a b : A} (ha : S a) (hb : S b) :
    coord e (a+b) = add c (coord e a) (coord e b) := by
  apply e.inj
  rw [map_coord _ _ (e.base.plus ha hb),e.add,map_coord _ _ ha,map_coord _ _ hb]

structure Target (T : A → Prop) (k : Nat) where
  map : A → V k
  plus : ∀ a b, W a → W b → map (a+b) = add k (map a) (map b)
  onto : ∀ y, ∃ a, W a ∧ map a = y
  kernel : ∀ x, W x → (map x = zero k ↔ T x)

namespace Target
variable (q : Target T k)

theorem eq_iff {a b : A} (ha : W a) (hb : W b) :
    q.map a = q.map b ↔ T (a-b) := by
  unfold W at hb
  rw [show a-b=a+b by grind,← q.kernel _ (wbase.plus ha hb),
    q.plus _ _ ha hb,MatrixHit.eq_iff]

def rep (y : V k) := Classical.choose (q.onto y)

theorem mem (y : V k) : W (q.rep y) := (Classical.choose_spec (q.onto y)).1
theorem image (y : V k) : q.map (q.rep y) = y := (Classical.choose_spec (q.onto y)).2

end Target

theorem target_exists (d : Domain A) (t : Base T) (wt : ∀ a, T a → W a)
    (hw : sz d W = 2^r) (ht : sz d T = 2^(r-k)) (kr : k ≤ r) :
    Nonempty (Target T k) := by
  obtain ⟨e⟩ := basis_exists d wbase (fun _ h => h) hw
  obtain ⟨M,hM,he⟩ := prescribe e d kr (S := T)
    ⟨t,by rintro _ rfl;exact t.zero,wt,ht⟩
  refine ⟨⟨fun a => act k r M (coord e a),?_,?_,?_⟩⟩
  · intro a b ha hb
    rw [coord_add e ha hb,act_add]
  · intro y
    obtain ⟨x,rfl⟩ := hM y
    exact ⟨_,e.mem x,by rw [coord_map]⟩
  · intro a ha
    rw [← he, ← ker_iff e M,map_coord e _ ha]

def reprMap (e : Basis S j) (q : Target T k) (N : Mat k j) (a : A) :=
  q.rep (act k j N (coord e a))

theorem repr_mod (e : Basis S j) (q : Target T k) (N : Mat k j) :
    ModMap S T (reprMap e q N) where
  mem := fun _ => q.mem _
  add := by
    intro a b ha hb
    unfold reprMap
    rw [← q.eq_iff (wbase.plus (q.mem _) (q.mem _)) (q.mem _),q.plus _ _ (q.mem _) (q.mem _)]
    rw [q.image,q.image,q.image,coord_add e ha hb,act_add]

theorem mod_linear (e : Basis S j) (q : Target T k) {f : A → A} (hf : ModMap S T f) :
    ∃ N : Mat k j, ∀ x, act k j N x = q.map (f (e.map x)) := by
  apply matrix_exists
  intro x y
  rw [e.add,← q.plus _ _ (hf.mem (e.mem x)) (hf.mem (e.mem y))]
  symm
  exact (q.eq_iff (wbase.plus (hf.mem (e.mem _)) (hf.mem (e.mem _)))
    (hf.mem (e.base.plus (e.mem _) (e.mem _)))).mpr (hf.add (e.mem x) (e.mem y))

theorem linear_diff (H : Fiber U P) (K : Fiber U' P') :
    ModMap (Flags.meet U U') (SumMem P P') (diff H.val K.val) := by
  have h := diff_linear H.property.1 K.property.1
  rw [common,kernelSum,H.property.2.1,H.property.2.2,K.property.2.1,K.property.2.2] at h
  exact h

variable (e : Basis (Flags.meet U U') j) (q : Target (SumMem P P') k)
variable (H : Fiber U P) (K : Fiber U' P')

def matrix := Classical.choose (mod_linear e q (linear_diff H K))

theorem matrix_act (x : V j) :
    act k j (matrix e q H K) x = q.map (diff H.val K.val (e.map x)) :=
  Classical.choose_spec (mod_linear e q (linear_diff H K)) x

theorem matrix_iff (N : Mat k j) :
    matrix e q H K = N ↔ realizes K (reprMap e q N) H := by
  constructor
  · intro h a ha
    obtain ⟨x,rfl⟩ := (e.range _).mp ha
    unfold reprMap
    rw [← q.eq_iff ((linear_diff H K).mem (e.mem x)) (q.mem _),q.image,
      coord_map,← matrix_act e q H K,h]
  · intro h
    apply mat_ext
    intro x
    have hh := h _ (e.mem x)
    unfold reprMap at hh
    rw [← q.eq_iff ((linear_diff H K).mem (e.mem x)) (q.mem _),q.image,coord_map] at hh
    exact (matrix_act e q H K x).trans hh

theorem matrix_uniform (d : Domain A) (four : ∀ x : A, W (x+x)) (hs : Domain (Fiber U P))
    (H₀ : Fiber U P) (M N : Mat k j) :
    sz hs (fun H => matrix e q H K = M) = sz hs (fun H => matrix e q H K = N) := by
  have h := uniform_difference four d hs H₀ K (repr_mod e q M) (repr_mod e q N)
  simp only [sz,show (fun H => matrix e q H K = M) = realizes K (reprMap e q M) from
    funext fun _ => propext (matrix_iff ..),
    show (fun H => matrix e q H K = N) = realizes K (reprMap e q N) from
    funext fun _ => propext (matrix_iff ..)]
  exact h


theorem uniform_sum {X Y : Type} (d : Domain X) (e : Domain Y)
    (f : X → Y) (g : Y → Nat)
    (h : ∀ _x : X, ∀ i j, sz d (fun y => f y=i) = sz d (fun y => f y=j)) :
    d.sum (fun x => g (f x))*e.card = d.card*e.sum g := by
  by_cases hx : ∃ x : X, True
  · obtain ⟨x,_⟩ := hx
    let a := sz d (fun y => f y = f x)
    have hc : d.card = a*e.card := by
      rw [← sz_full d,← sz_full e]
      apply uniform_fibers d e f _ _ _ (fun _ _ => trivial)
      intro y _
      simp only [true_and]
      exact h x y _
    have he : d.sum (fun x => g (f x)) = a * e.sum g := by
      rw [d.split e f,← e.mulLeft]
      apply e.congr
      intro y
      rw [show a = sz d (fun z => f z=y) from h x _ _,sz,← d.mulRight]
      apply d.congr
      intro z
      by_cases hz : f z=y <;> simp [ind,hz]
    rw [hc,he,Nat.mul_right_comm]
  · have hz (f : X → Nat) : d.sum f = 0 :=
      zero_all d (fun x => (hx ⟨x,trivial⟩).elim)
    simp only [Domain.card,hz,Nat.zero_mul]

theorem matrix_sum (d : Domain A) (four : ∀ x : A, W (x+x))
    (hs : Domain (Fiber U P)) (f : Mat k j → Nat) :
    hs.sum (fun H => f (matrix e q H K))*2^(k*j) = hs.card*matrices k j f := by
  rw [← mat_card,← mat_sum]
  exact uniform_sum _ _ (fun H => matrix e q H K) f (fun H => matrix_uniform e q K d four hs H)

theorem image_iff (a : A) :
    soc (SumMem H.val K.val) a ↔ W a ∧ spans k j (matrix e q H K) (q.map a) := by
  have h := sum_image H.property.1 K.property.1 a
  rw [common,kernelSum,H.property.2.1,H.property.2.2,K.property.2.1,K.property.2.2] at h
  constructor
  · intro ha
    obtain ⟨x,hx,he⟩ := h.mp ha
    obtain ⟨v,rfl⟩ := (e.range _).mp hx
    refine ⟨ha.2,v,?_⟩
    rw [matrix_act]
    exact ((q.eq_iff ha.2 ((linear_diff H K).mem hx)).mpr he).symm
  · rintro ⟨ha,v,hv⟩
    rw [matrix_act] at hv
    exact h.mpr ⟨_,e.mem v,(q.eq_iff ha ((linear_diff H K).mem (e.mem v))).mp hv.symm⟩

theorem fiber_size (d : Domain A) (q : Target T k) (wt : ∀ a, T a → W a)
    (y : V k) : sz d (fun a => W a ∧ q.map a = y) = sz d T := by
  obtain ⟨b,hb,rfl⟩ := q.onto y
  refine Eq.trans ?_ (translate_sz d T b)
  congr 1
  funext a
  exact propext ⟨fun h => (q.eq_iff h.1 hb).mp h.2,fun h => by
    have ha := wbase.plus (wt _ h) hb
    rw [AddCommGroup.sub_add_cancel] at ha
    exact ⟨ha,(q.eq_iff ha hb).mpr h⟩⟩

include H K in
theorem soc_le (a : A) (ha : SumMem P P' a) : W a := by
  obtain ⟨b,c,hb,hc,rfl⟩ := ha
  rw [← H.property.2.2] at hb
  rw [← K.property.2.2] at hc
  exact wbase.plus hb.2 hc.2

def imageSize (M : Mat k j) := sz (vecDomain k) (spans k j M)

theorem image_size (d : Domain A) :
    sz d (soc (SumMem H.val K.val)) = sz d (SumMem P P') * imageSize (matrix e q H K) := by
  apply uniform_fibers d (vecDomain k) q.map _ _ _ (fun a ha => ((image_iff e q H K a).mp ha).2)
  intro y hy
  refine Eq.trans ?_ (fiber_size d q (soc_le H K) y)
  congr 1
  funext a
  rw [image_iff e q H K]
  exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hy⟩,h.2⟩⟩

def loss (M : Mat k j) := k - (imageSize M).log2

def missed (d : Domain A) (r : Nat) (H K : A → Prop) :=
  r - (sz d (soc (SumMem H K))).log2

theorem exact_loss (d : Domain A) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r) :
    missed d r H.val K.val = loss (matrix e q H K) := by
  obtain ⟨u,hu,he⟩ := dim_exists d (soc_base (H.property.1.join K.property.1))
    wbase (fun _ ha => ha.2) hw
  have h := image_size e q H K d
  rw [he,ht] at h
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^(r-k) ≤ 2^u by rw [h]; exact Nat.le_mul_of_pos_right _ (sz_pos _
      (p := spans k j (matrix e q H K)) (d := vecDomain k) (spans_zero ..)))
  have hv : imageSize (matrix e q H K) = 2^(u-(r-k)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (r-k))
    rw [← h,← Nat.pow_add,Nat.add_sub_of_le le]
  rw [missed,loss,he,hv,Nat.log2_two_pow,Nat.log2_two_pow]
  omega

include e q in
theorem fiber_law (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hs : Domain (Fiber U P)) (f : Nat → Nat) :
    hs.sum (fun H => f (missed d r H.val K.val))*2^(k*j) =
      hs.card*matrices k j (fun N => f (loss N)) := by
  have hh := matrix_sum e q K d four hs (fun N => f (loss N))
  simpa only [← exact_loss e q _ K d hw ht kr] using hh


theorem fiber_pair_law (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hj : sz d (Flags.meet U U') = 2^j)
    (hs : Domain (Fiber U P)) (ks : Domain (Fiber U' P')) (f : Nat → Nat) :
    (hs.sum fun H => ks.sum (fun K => f (missed d r H.val K.val)))*2^(k*j) =
      hs.card*ks.card*matrices k j (fun N => f (loss N)) := by
  rw [hs.swap,← ks.mulRight]
  by_cases hh : ∃ H : Fiber U P, True
  · obtain ⟨H,_⟩ := hh
    have h1 : Base U := H.property.2.1 ▸ dbl_base H.property.1
    have h2 : Base P := H.property.2.2 ▸ soc_base H.property.1
    have wu (x : A) (h : U x) : W x := by
      rw [← H.property.2.1] at h
      exact (flag four H.property.1 _ h).2
    rw [Nat.mul_comm hs.card,Nat.mul_assoc,← ks.const]
    apply ks.congr
    intro K
    have h1' : Base U' := K.property.2.1 ▸ dbl_base K.property.1
    have h2' : Base P' := K.property.2.2 ▸ soc_base K.property.1
    obtain ⟨e⟩ := basis_exists d (meet_base h1 h1') (fun _ hx => wu _ hx.1) hj
    obtain ⟨q⟩ := target_exists d (h2.join h2') (soc_le H K) hw ht kr
    exact fiber_law e q K d four hw ht kr hs f
  · have he (g : Fiber U P → Nat) : hs.sum g = 0 :=
      zero_all hs (fun H => (hh ⟨H,trivial⟩).elim)
    have hz : hs.card = 0 := he _
    simp only [he,hz,Nat.zero_mul,ks.const,Nat.mul_zero]

def fiberDomain (d : Domain A) (U P : A → Prop) : Domain (Fiber U P) :=
  restrict (predicates d) (realization U P)

theorem fiber_card (d : Domain A) (U P : A → Prop) :
    (fiberDomain d U P).card = lifts d U P := by
  have he := restrict_sum (predicates d) (realization U P) (fun _ => 1)
  exact he.symm

def matrixMean (k j : Nat) (f : Nat → Nat) : Rat :=
  (matrices k j (fun N => f (loss N)) : Rat) / ((2^(k*j) : Nat) : Rat)

theorem lift_mean (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hj : sz d (Flags.meet U U') = 2^j) (f : Nat → Nat) :
    (((fiberDomain d U P).sum fun H => (fiberDomain d U' P').sum
      (fun K => f (missed d r H.val K.val))) : Rat) =
      (lifts d U P : Rat)*lifts d U' P'*matrixMean k j f := by
  have h := fiber_pair_law d four hw ht kr hj (fiberDomain d U P) (fiberDomain d U' P') f
  rw [fiber_card,fiber_card] at h
  have he := congrArg (fun i : Nat => (i : Rat)) h
  simp only [Rat.natCast_mul] at he
  rw [matrixMean,Rat.div_def,← Rat.mul_assoc,← he,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))),Rat.mul_one]

end
end Dicyclic.LiftMaps

end
section -- NullLaw

/-! The distribution of the common part in the forced subspace. Conditional
sampling of two arbitrary lower spaces and a single unconditioned matrix
are compared for every subset of possible nullities. -/
namespace Dicyclic.NullLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.Flags Dicyclic.OrderTypes Dicyclic.KernelFlags
open Dicyclic.Variation Dicyclic.Tails Dicyclic.MatrixHit
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {X Y X' Y' : Type}

def both (p : X → Prop) (q : Y → Prop) (a : X × Y) := p a.1 ∧ q a.2

theorem product_size (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) :
    sz (prodDomain d e) (both p q) = sz d p * sz e q := by
  unfold sz
  rw [product_sum d e,← d.mulRight]
  apply d.congr
  intro x
  rw [← e.mulLeft]
  apply e.congr
  intro y
  by_cases hx : p x <;> by_cases hy : q y <;> simp [ind,both,hx,hy]

def joint (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (f : X → Y → Prop) : Rat :=
  RelativeFlags.prob (prodDomain d e) (both p q) (fun a => f a.1 a.2)

theorem ratio_cancel (m n k : Nat) (hk : 0 < k) :
    ((m*k:Nat):Rat)/((n*k:Nat):Rat) = (m:Rat)/n := by
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hk))
  grind

theorem product_error (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (f : X → Y → Prop) :
    Close (joint d e p q f) (joint d e (fun _ => True) (fun _ => True) f)
      ((sz d (fun x => ¬ p x) : Rat)/d.card + (sz e (fun y => ¬ q y) : Rat)/e.card) := by
  have hv := Nat.lt_of_lt_of_le hp (sz_le d p)
  have h := RelativeFlags.conditional_error (prodDomain d e)
    (s := both (fun _ => True) q) (t := both p q) (fun _ h => ⟨trivial,h.2⟩)
    (by rw [product_size]; exact Nat.mul_pos hp hq) (fun a => f a.1 a.2)
  have h' := RelativeFlags.conditional_error (prodDomain d e)
    (s := both (fun _ => True) (fun _ => True)) (t := both (fun _ => True) q)
    (fun _ _ => ⟨trivial,trivial⟩)
    (by rw [product_size,sz_full]; exact Nat.mul_pos hv hq) (fun a => f a.1 a.2)
  have b : (fun a : X × Y => both (fun _ => True) q a ∧ ¬ both p q a) =
      both (fun x => ¬ p x) q := by
    funext a
    unfold both
    grind
  have b' : (fun a : X × Y => both (fun _ => True) (fun _ => True) a ∧
      ¬ both (fun _ => True) q a) = both (fun _ => True) (fun y => ¬q y) := by
    funext a
    simp [both]
  dsimp only at h h'
  rw [b,product_size,product_size,sz_full,ratio_cancel _ _ _ hq] at h
  rw [b',product_size,product_size,sz_full,sz_full,Nat.mul_comm d.card,
    Nat.mul_comm d.card,ratio_cancel _ _ _ hv] at h'
  exact Close.trans h h'

theorem cross_iff {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    (i:Rat)/u = (j:Rat)/v ↔ i*v=j*u := by
  constructor
  · intro h
    have e := congrArg (fun x : Rat => x * ((u:Rat)*v)) h
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hu)),
      Rat.mul_comm (u:Rat),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hv)),
      ← Rat.natCast_mul,← Rat.natCast_mul] at e
    exact Rat.natCast_inj.mp e
  · intro h
    exact Rat.le_antisymm (RelativeFlags.ratio_le hu hv (Nat.le_of_eq h))
      (RelativeFlags.ratio_le hv hu (Nat.le_of_eq h.symm))

theorem joint_swap (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (f : X → Y → Prop) : joint d e p q f = joint e d q p (fun y x => f x y) := by
  unfold joint RelativeFlags.prob
  rw [product_size,product_size,Nat.mul_comm (sz d p)]
  congr 2
  unfold sz
  rw [product_sum d e,product_sum e d,d.swap]
  apply e.congr
  intro y
  apply d.congr
  intro x
  simp [ind,both,and_comm]

theorem joint_map_right (d : Domain X) (e : Domain Y) (e' : Domain Y')
    (p : X → Prop) (q : Y → Prop) (q' : Y' → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (hq' : 0 < sz e' q')
    (T : Y → Y') (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g)
    (f : X → Y' → Prop) : joint d e p q (fun x y => f x (T y)) = joint d e' p q' f := by
  unfold joint RelativeFlags.prob
  rw [product_size,product_size]
  apply (cross_iff (Nat.mul_pos hp hq) (Nat.mul_pos hp hq')).mpr
  rw [Nat.mul_comm (sz d p),Nat.mul_comm (sz d p),← Nat.mul_assoc,← Nat.mul_assoc]
  apply congrArg (· * sz d p)
  unfold sz
  rw [product_sum d e,product_sum d e',← d.mulRight,← d.mulRight]
  apply d.congr
  intro x
  have he := (cross_iff hq hq').mp (H (f x))
  by_cases hx : p x
  · refine Eq.trans ?_ (Eq.trans he ?_)
    · apply congrArg (· * sz e' q')
      apply e.congr
      intro y
      simp [ind,both,hx]
    · apply congrArg (· * sz e q)
      apply e'.congr
      intro y
      simp [ind,both,hx]
  · simp [ind,both,hx,Domain.const]

theorem joint_map (d : Domain X) (e : Domain Y) (d' : Domain X') (e' : Domain Y')
    (p : X → Prop) (q : Y → Prop) (p' : X' → Prop) (q' : Y' → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (hp' : 0 < sz d' p') (hq' : 0 < sz e' q')
    (S : X → X') (T : Y → Y')
    (G : ∀ g, RelativeFlags.prob d p (fun x => g (S x)) = RelativeFlags.prob d' p' g)
    (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g)
    (f : X' → Y' → Prop) :
    joint d e p q (fun x y => f (S x) (T y)) = joint d' e' p' q' f := by
  rw [joint_map_right d e e' p q q' hp hq hq' T H (fun x y => f (S x) y),
      joint_swap, joint_map_right e' d d' q' p p' hq' hp hp' S G (fun y x => f x y),joint_swap]


theorem bad_card (r c : Nat) :
    sz (matDomain r c) (fun M => ¬full r c M) = bad r c := by
  rw [sz,mat_sum]
  unfold bad
  apply congrArg (matrices r c)
  funext M
  by_cases h : full r c M <;> simp [ind,h]

theorem good_pos {r c : Nat} (rc : r ≤ c) :
    0 < sz (matDomain r c) (full r c) := by
  have e := sz_remove (matDomain r c) (q := full r c) (p := fun _ => True) (fun _ _ => trivial)
  simp only [sz_full,mat_card,true_and,bad_card] at e
  have := full_positive _ _ rc
  omega

theorem ker_power (r c : Nat) (M : Mat r c) : ∃ j ≤ c, kerSize r c M = 2^j := by
  induction c with
  | zero => exact ⟨0,Nat.le_refl _,by simp [kerSize,vectors,act]⟩
  | succ c ih =>
    obtain ⟨j,hj,he⟩ := ih M.2
    unfold kerSize at *
    rw [vectors]
    simp only [act,Bool.false_eq_true,ite_false,ite_true,eq_iff,he]
    by_cases h : spans r c M.2 M.1
    · obtain ⟨y,hy⟩ := h
      have et := vectors_translation c y
        (fun x => if act r c M.2 x = zero r then 1 else 0)
      simp only [act_add,hy,eq_iff,he] at et
      exact ⟨j+1,by omega,by rw [et,Nat.pow_succ,Nat.mul_two]⟩
    · refine ⟨j, by omega, ?_⟩
      have hn : ∀ x, act r c M.2 x ≠ M.1 := fun x hx => h ⟨x,hx⟩
      simp [hn,vectors_const]

def nullity (r c : Nat) (M : Mat r c) := Nat.log2 (kerSize r c M)

theorem nullity_spec (r c : Nat) (M : Mat r c) :
    nullity r c M ≤ c ∧ kerSize r c M = 2 ^ nullity r c M := by
  obtain ⟨j,hj,he⟩ := ker_power r c M
  rw [nullity,he,Nat.log2_two_pow]
  exact ⟨hj,rfl⟩

def pmf (r c j : Nat) := MatrixHit.prob r c (fun M => nullity r c M = j)

theorem common_law (l k m a b : Nat) (P : Nat → Prop) :
    joint (matDomain k (m+b)) (matDomain l (m+a)) (fun _ => True) (fun _ => True)
      (fun N M => P (Nat.log2 (commonSize l k m a b M N))) =
        MatrixHit.prob (l+k) m (fun M => P (nullity (l+k) m M)) := by
  rw [joint,RelativeFlags.prob,product_size,sz_full,sz_full,mat_card,mat_card]
  rw [sz,product_sum (matDomain k (m+b)) (matDomain l (m+a))]
  simp only [ind,both,and_self,true_and,mat_sum,common_ker]
  rw [matrices_restrict_stack l k m a b
      (fun M => if P (Nat.log2 (kerSize (l+k) m M)) then 1 else 0),
    Nat.mul_comm (2^(l*a+k*b)), ← Nat.pow_add,
    show k*(m+b)+l*(m+a)=(l+k)*m+(l*a+k*b) by grind, Nat.pow_add 2 ((l+k)*m),ratio_cancel _ _ _ (Nat.two_pow_pos _)]
  rfl


open Dicyclic.InternalBounds Dicyclic.MomentLaw

theorem pmf_nn (r m j : Nat) : 0 ≤ pmf r m j := by
  rw [pmf,MatrixHit.prob]
  have hp := Rat.natCast_pos.mpr (Nat.two_pow_pos (r*m))
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.zero_mul]
  exact Rat.natCast_nonneg

theorem total_cast (f : Nat → Nat) (m : Nat) :
    sum (unsigned m) (fun j => (f j : Rat)) = (totalTo f m : Rat) := by
  induction m with
  | zero => simp [unsigned,sum,totalTo,Rat.add_zero]
  | succ m ih => rw [unsigned,sum,ih,totalTo,Rat.natCast_add,Rat.add_comm]

theorem pmf_weighted (r m : Nat) (f : Nat → Nat) :
    sum (unsigned m) (fun j => pmf r m j * (f j:Rat)) =
    (matrices r m (fun M => f (nullity r m M)) : Rat) / ((2^(r*m) : Nat):Rat) := by
  let d := matDomain r m
  let g (M : Mat r m) (j : Nat) := if j=nullity r m M then f j else 0
  have e (j : Nat) : pmf r m j * (f j:Rat) =
      (d.sum (fun M => g M j) : Rat) * (((2^(r*m) : Nat):Rat))⁻¹ := by
    rw [pmf,MatrixHit.prob,Rat.div_def,← mat_sum]
    have hg : d.sum (fun M => g M j) =
        d.sum (fun M => if nullity r m M = j then 1 else 0) * f j := by
      rw [← d.mulRight]
      apply d.congr
      intro M
      by_cases h : nullity r m M = j <;> unfold g <;> split <;> grind
    rw [hg,Rat.natCast_mul]
    unfold d
    grind
  simp only [e]
  rw [sum_right,total_cast,total_sum d g,Rat.div_def,← mat_sum]
  have he : d.sum (fun M => totalTo (g M) m) = d.sum (fun M => f (nullity r m M)) :=
    d.congr fun M => total_single f (nullity_spec _ _ M).1
  rw [he]

theorem pmf_total (r m : Nat) : sum (unsigned m) (pmf r m) = 1 := by
  have h := pmf_weighted r m (fun _ => 1)
  simp only [Rat.natCast_ofNat,Rat.mul_one,matrices_const,Nat.mul_one] at h
  rw [h,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _)))]

def law (r m : Nat) : Law := ⟨m,pmf r m,pmf_nn r m⟩

def average (r m t : Nat) (x : Int) (L : Nat) :=
  sum (unsigned m) (fun j => pmf r m j * (q (t*j) * IntersectionLimit.R (x-j) t L))

theorem regular_scale {f : Nat → Rat} (h : Regular f) {a : Rat} (ha : 0 ≤ a) :
    Regular (fun i => a * f i) := by
  intro ε he
  have hp : 0 < a+1 := by grind
  have hb : 0 < ε/(a+1) := (Rat.lt_div_iff hp).mpr (by grind)
  obtain ⟨N,hN⟩ := h (ε/(a+1)) hb
  refine ⟨N, fun i j hi hj => ?_⟩
  apply ((hN i j hi hj).scale ha).enlarge
  have := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
  grind

theorem regular_sum (s : List X) {f : X → Nat → Rat} (h : ∀ x, Regular (f x)) :
    Regular (fun i => sum s (fun x => f x i)) := by
  induction s with
  | nil => exact fun ε he => ⟨0, fun _ _ _ _ => by simp [sum,Close,Rat.zero_add,Rat.le_of_lt he]⟩
  | cons x xs ih =>
    intro ε he
    obtain ⟨N,hN⟩ := h x (ε/2) (by grind)
    obtain ⟨M,hM⟩ := ih (ε/2) (by grind)
    refine ⟨N+M,fun i j hi hj => ?_⟩
    have h1 := hN i j (by omega) (by omega)
    have h2 := hM i j (by omega) (by omega)
    simp only [sum]
    unfold Close at *
    grind

theorem average_regular (r m t : Nat) (x : Int) : Regular (average r m t x) :=
  regular_sum (unsigned m) (fun j => regular_scale
    (regular_scale (IntersectionLimit.R_regular (x-j) t) (q_nn (t*j))) (pmf_nn r m j))


theorem mat_prob {r c : Nat} (E : Mat r c → Prop) :
    RelativeFlags.prob (matDomain r c) (full r c) E = givenFull r c E := by
  unfold RelativeFlags.prob givenFull sz
  rw [mat_sum,mat_sum]
  simp only [and_comm]
  congr 2
  apply congrArg (matrices r c)
  funext M
  by_cases h : E M <;> by_cases h' : full r c M <;> simp [ind,h,h']

variable {A : Type} [IntModule A] {S U V : A → Prop} {m a b l k r c : Nat}

theorem sub_pos (e : Basis U c) (d : Domain A) (rc : r ≤ c) :
    0 < sz (predicates d) (subs d (fun x => x=0) U (2^(c-r))) := by
  obtain ⟨M,hM⟩ := sz_iff.mp (good_pos rc)
  exact sz_pos _ (full_kernel e d M hM rc)

def lower (d : Domain A) (U : A → Prop) (b : Nat) := subs d (fun x => x=0) U (2^b)

def commonRank (d : Domain A) (S U V : A → Prop) :=
  Nat.log2 (sz d (meet (meet U S) (meet V S)))

def commonProb (d : Domain A) (S U V : A → Prop) (i j : Nat) (E : Nat → Prop) :=
  joint (predicates d) (predicates d) (lower d U i) (lower d V j)
    (fun T T' => E (commonRank d S T T'))

/-- A bound in total variation on the actual pair of uniform lower spaces
in arbitrary ambient subspaces containing the same m-plane. No independence
of the two ambient subspaces is required. -/
theorem common_error (d : Domain A) (s : Base S) (u : Base U) (v : Base V)
    (su : ∀ x, S x → U x) (sv : ∀ x, S x → V x)
    (wu : ∀ x, U x → W x) (wv : ∀ x, V x → W x)
    (hs : sz d S = 2^m) (hu : sz d U = 2^(m+a)) (hv : sz d V = 2^(m+b))
    (hl : l ≤ m+a) (hk : k ≤ m+b) (E : Nat → Prop) :
    Close (commonProb d S U V (m+a-l) (m+b-k) E)
      (MatrixHit.prob (l+k) m (fun M => E (nullity (l+k) m M)))
      (q (m+a-l) + q (m+b-k)) := by
  obtain ⟨e⟩ := basis_exists d s (fun x h => wu x (su x h)) hs
  obtain ⟨u',hu'⟩ := basis_extend d e u su wu hu
  obtain ⟨v',hv'⟩ := basis_extend d e v sv wv hv
  let P := fun T T' => E (commonRank d S T T')
  have hmap := joint_map _ _ _ _ _ _ _ _ (good_pos hl) (good_pos hk)
    (sub_pos u' d hl) (sub_pos v' d hk) (ker u') (ker v')
    (fun g => (mat_prob _).trans (uniform_kernel u' d hl g))
    (fun g => (mat_prob _).trans (uniform_kernel v' d hk g)) P
  have h := product_error _ _ _ _ (good_pos hl) (good_pos hk)
    (fun M N => P (ker u' M) (ker v' N))
  rw [hmap,joint_swap _ _ (fun _ => True),bad_card,bad_card,mat_card,mat_card] at h
  have hh := h.enlarge (show _ ≤ q (m+a-l) + q (m+b-k) by have := bad_prob _ _ hl; have := bad_prob _ _ hk; grind)
  unfold P commonRank at hh
  simp only [common_count d e u' v' hu' hv'] at hh
  rw [common_law] at hh
  exact hh

end
end Dicyclic.NullLaw

end
section -- KernelLaw

/-! Conditional laws on an actual upper flag pair and on the two
matrices in the unconditioned experiment. -/
namespace Dicyclic.KernelLaw

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw
open Dicyclic.Tails Dicyclic.Variation
open scoped Classical
noncomputable section
variable {X Y : Type} {A : Type} [IntModule A] {S U T P P' : A → Prop}
variable {b b' c c' m n r j k : Nat}
set_option maxHeartbeats 600000

def rs (d : Domain X) := sum d.items
def sel (d : Domain X) (s : X → Prop) (f : X → Rat) :=
  rs d (fun x => if s x then f x else 0)
def avg (d : Domain X) (s : X → Prop) (f : X → Rat) := sel d s f / (sz d s : Rat)

theorem sum_eq (l : List X) {f g : X → Rat} (h : ∀ x ∈ l, f x=g x) : sum l f = sum l g :=
  Rat.le_antisymm (sum_mono _ fun x hx => by rw [h x hx];exact Rat.le_refl)
    (sum_mono _ fun x hx => by rw [h x hx];exact Rat.le_refl)

theorem sum_zero (l : List X) : sum l (fun _ => 0) = 0 := by
  induction l <;> simp_all [sum,Rat.add_zero]

theorem sum_swap (l : List X) (v : List Y) (f : X → Y → Rat) :
    sum l (fun x => sum v (f x)) = sum v (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil => simp [sum,sum_zero]
  | cons x xs ih => simp only [sum,sum_add,ih]

theorem single (l : List X) (h : l.Nodup) (x : X) (hx : x ∈ l) (c : Rat) :
    sum l (fun y => if y=x then c else 0) = c := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|h
    · rw [sum,ite_eq_left (Eq.refl x),show sum l (fun y => if y=x then c else 0) = 0 from ?_,Rat.add_zero]
      exact Eq.trans (sum_eq l (fun y hy => ite_eq_right (fun (e : y=x) => hn (e ▸ hy)))) (sum_zero l)
    · rw [sum,ite_eq_right (fun (e : a=x) => hn (e.symm ▸ h)),Rat.zero_add,ih hd h]

theorem rs_eq (d : Domain X) {f g : X → Rat} (h : ∀ x, f x = g x) : rs d f = rs d g :=
  congrArg (rs d) (funext h)

theorem rs_nat (d : Domain X) (f : X → Nat) :
    rs d (fun x => (f x : Rat)) = (d.sum f : Rat) := by
  unfold rs Domain.sum
  induction d.items <;> simp_all [sum]

theorem sel_norm (d : Domain X) (s : X → Prop) (f : X → Rat) :
    sel d s f = rs d (fun x => (ind s x : Rat) * f x) := by
  apply rs_eq
  intro x
  by_cases hx : s x <;> simp [ind,hx]

theorem sel_const (d : Domain X) (s : X → Prop) (a : Rat) :
    sel d s (fun _ => a) = (sz d s : Rat)*a := by
  rw [sel_norm]
  change sum d.items (fun x => (ind s x : Rat)*a) = _
  rw [sum_right]
  exact congrArg (·*a) (rs_nat d _)

theorem sel_congr (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x=g x) :
    sel d s f = sel d s g := by
  apply rs_eq
  intro x
  split
  · exact h _ (by assumption)
  · rfl

theorem sel_mono (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x≤g x) :
    sel d s f ≤ sel d s g := by
  apply sum_mono
  intro x _
  split
  · exact h _ (by assumption)
  · exact Rat.le_refl

theorem sel_mul (d : Domain X) (s : X → Prop) (f : X → Rat) (a : Rat) :
    sel d s (fun x => a*f x) = a*sel d s f := by
  unfold sel rs
  rw [← sum_left]
  apply sum_eq
  intro x _
  split <;> simp

theorem sel_add (d : Domain X) (s : X → Prop) (f g : X → Rat) :
    sel d s (fun x => f x+g x) = sel d s f + sel d s g := by
  unfold sel rs
  rw [← sum_add]
  apply sum_eq
  intro x _
  split <;> simp only [Rat.add_zero]

theorem sel_swap (d : Domain X) (s : X → Prop) (e : Domain Y) (t : Y → Prop)
    (f : X → Y → Rat) :
    sel d s (fun x => sel e t (f x)) = sel e t (fun y => sel d s (fun x => f x y)) := by
  simp only [sel_norm,rs,← sum_left]
  rw [sum_swap]
  exact sum_eq _ (fun _ _ => sum_eq _ (fun _ _ => by rw [← Rat.mul_assoc,Rat.mul_comm _ (ind t _ : Rat),Rat.mul_assoc]))

theorem sel_cast (d : Domain X) (s : X → Prop) (f : X → Nat) :
    sel d s (fun x => (f x : Rat)) = (d.sum (fun x => if s x then f x else 0) : Rat) := by
  rw [← rs_nat]
  apply rs_eq
  intro x
  split <;> rfl

theorem sel_one (d : Domain X) (s : X → Prop) :
    sel d s (fun _ => 1) = (sz d s : Rat) := by rw [sel_const,Rat.mul_one]

theorem sel_event (d : Domain X) (s t : X → Prop) :
    sel d s (fun x => if t x then 1 else 0) = (sz d (fun x => s x ∧ t x) : Rat) := by
  rw [← sel_one]
  apply rs_eq
  intro x
  by_cases hx : s x <;> simp [hx]

theorem avg_unit (d : Domain X) (s : X → Prop) {f : X → Rat} (h : ∀ x, s x → 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg d s f ∧ avg d s f ≤ 1 := by
  by_cases hz : sz d s = 0
  · simp [avg,hz,Rat.div_def];decide
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hl := sel_mono d s (f := fun _ => 0) (g := f) (fun x hx => (h x hx).1)
  have hu := sel_mono d s (g := fun _ => 1) (f := f) (fun x hx => (h x hx).2)
  rw [sel_const,Rat.mul_zero] at hl
  rw [sel_one] at hu
  unfold avg
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp
  · rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hl
  · rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hu

theorem avg_event (d : Domain X) (s t : X → Prop) :
    avg d s (fun x => if t x then 1 else 0) = RelativeFlags.prob d s t := by
  rw [avg,sel_event]
  rfl

theorem avg_constant (d : Domain X) (s : X → Prop) (a : Rat) (hp : 0 < sz d s) :
    avg d s (fun _ => a) = a := by
  rw [avg,sel_const,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))]

theorem avg_close (d : Domain X) (s : X → Prop) {f : X → Rat} {c ε : Rat}
    (h : ∀ x, s x → Close (f x) c ε) (hp : 0 < sz d s) : Close (avg d s f) c ε := by
  have hu := sel_mono d s (f := f) (g := fun _ => c+ε) (fun x hx => (h x hx).1)
  have hl := sel_mono d s (f := fun _ => c) (g := fun x => f x+ε) (fun x hx => (h x hx).2)
  rw [sel_const] at hu
  rw [sel_add,sel_const,sel_const] at hl
  have hs := Rat.natCast_pos.mpr hp
  unfold avg
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hs
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt hs),Rat.mul_comm]
    exact hu
  · rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hs),Rat.mul_comm ε,Rat.mul_comm c]
    exact hl


theorem unsigned_list (m : Nat) :
    (unsigned m).Nodup ∧ ∀ i, i ∈ unsigned m ↔ i ≤ m := by
  induction m with
  | zero => simp [unsigned]
  | succ m ih =>
    rw [unsigned,List.nodup_cons]
    simp only [ih.1,ih.2,List.mem_cons]
    exact ⟨⟨by omega,trivial⟩,fun i => by omega⟩

theorem sel_swap_sum (d : Domain X) (s : X → Prop) (l : List Y) (f : X → Y → Rat) :
    sel d s (fun x => sum l (f x)) = sum l (fun y => sel d s (fun x => f x y)) := by
  simp only [sel_norm,rs,← sum_left]
  exact sum_swap _ _ _

theorem histogram (d : Domain X) (s : X → Prop) (v : X → Nat) (hv : ∀ x, s x → v x ≤ r)
    (f : Nat → Rat) :
    avg d s (fun x => f (v x)) = sum (unsigned r) (fun i =>
      f i * RelativeFlags.prob d s (fun x => v x = i)) := by
  have h : sel d s (fun x => f (v x)) = sel d s (fun x =>
      sum (unsigned r) (fun i => f i * (if v x=i then 1 else 0))) := by
    apply sel_congr
    intro x hx
    symm
    refine Eq.trans ?_ (single _ (unsigned_list r).1 _ ((unsigned_list r).2 _ |>.mpr (hv x hx)) _)
    apply sum_eq
    intro i _
    by_cases he : v x=i
    · subst i; simp [Rat.mul_one]
    · simp [he,Ne.symm he,Rat.mul_zero]
  rw [avg,h,sel_swap_sum]
  have he (i : Nat) : sel d s (fun x => if v x=i then 1 else 0) =
      (sz d (fun x => s x ∧ v x=i) : Rat) := by
    rw [← sel_one]
    apply rs_eq
    intro x
    by_cases hx : s x <;> simp [hx]
  simp only [sel_mul,he,RelativeFlags.prob,Rat.div_def,sum_right,← Rat.mul_assoc]

theorem tv_left {g h : Nat → Rat} {ε : Rat} (r : Nat)
    (ht : ∀ P : Nat → Prop,
      sum (unsigned r) (fun i => (if P i then 1 else 0) * g i) ≤
      sum (unsigned r) (fun i => (if P i then 1 else 0) * h i) + ε)
    {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    sum (unsigned r) (fun i => f i*g i) ≤ sum (unsigned r) (fun i => f i*h i) + ε := by
  let P i := h i ≤ g i
  letI (i : Nat) : Decidable (P i) := Classical.propDecidable _
  have h₀ := ht P
  have he : sum (unsigned r) (fun i => f i*g i - f i*h i) ≤
      sum (unsigned r) (fun i => (if P i then 1 else 0) * g i - (if P i then 1 else 0)*h i) := by
    apply sum_mono
    intro i _
    by_cases hP : P i
    · rw [ite_eq_left hP]
      have aux (a b z : Rat) (h : b ≤ a) (hz : z ≤ 1) : z*a-z*b ≤ 1*a-1*b := by
        have := Rat.mul_le_mul_of_nonneg_right hz (show 0 ≤ a-b by grind);grind
      exact aux _ _ _ hP (hf i).2
    · rw [ite_eq_right hP]
      have aux (a b z : Rat) (h : ¬b ≤ a) (hz : 0 ≤ z) : z*a-z*b ≤ 0*a-0*b := by
        have := Rat.mul_le_mul_of_nonneg_left (show a ≤ b by grind) hz;grind
      exact aux _ _ _ hP (hf i).1
  rw [sum_sub,sum_sub] at he
  have aux (a b c d e : Rat) (h : a-b≤c-d) (h' : c≤d+e) : a≤b+e := by grind
  exact aux _ _ _ _ _ he h₀

theorem tv_weighted (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop)
    (v : X → Nat) (w : Y → Nat) (hv : ∀ x, s x → v x ≤ r) (hw : ∀ y, t y → w y ≤ r)
    {ε : Rat} (ht : ∀ P : Nat → Prop, Close (RelativeFlags.prob d s (fun x => P (v x)))
      (RelativeFlags.prob e t (fun y => P (w y))) ε)
    {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Close (avg d s (fun x => f (v x))) (avg e t (fun y => f (w y))) ε := by
  have h₀ (P : Nat → Prop) := ht P
  have h₁ (P : Nat → Prop) := histogram d s v hv (fun i => if P i then 1 else 0)
  have h₂ (P : Nat → Prop) := histogram e t w hw (fun i => if P i then 1 else 0)
  simp only [avg_event] at h₁ h₂
  simp only [h₁,h₂] at h₀
  rw [histogram d s v hv,histogram e t w hw]
  exact ⟨tv_left _ (fun P => (h₀ P).1) hf,tv_left _ (fun P => (h₀ P).2) hf⟩

theorem sel_product (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop)
    (f : X → Y → Rat) :
    sel (prodDomain d e) (both s t) (fun a => f a.1 a.2) =
      sel d s (fun x => sel e t (f x)) := by
  let g (a : X × Y) := if both s t a then f a.1 a.2 else 0
  let o := prodDomain d e
  have eq (a : X × Y) : g a = sum o.items (fun z => (ind (fun w => w=z) a : Rat)*g z) := by
    refine Eq.trans (single _ o.distinct a (o.complete a) _).symm ?_
    apply sum_eq
    intro z _
    by_cases h : a=z
    · subst z;simp [ind,Rat.one_mul]
    · simp [ind,h,Ne.symm h]
  change sum o.items g = _
  have hr : sel d s (fun x => sel e t (f x)) =
      sum d.items (fun x => sum e.items (fun y => g (x,y))) := by
    apply sum_eq
    intro x _
    by_cases hx : s x
    · rw [ite_eq_left hx]
      exact sum_eq _ (fun y _ => by simp [g,both,hx])
    · rw [ite_eq_right hx,← sum_zero e.items]
      exact sum_eq _ (fun y _ => by simp [g,both,hx])
  rw [hr]
  have he : (fun x y => g (x,y)) = fun x y =>
      sum o.items (fun z => (ind (fun w => w=z) (x,y) : Rat)*g z) :=
    funext fun x => funext fun y => eq (x,y)
  rw [show (fun x => sum e.items fun y => g (x,y)) =
    (fun x => sum e.items fun y => sum o.items (fun z =>
      (ind (fun w => w=z) (x,y) : Rat)*g z)) from congrArg
      (fun f : X → Y → Rat => fun x => sum e.items (f x)) he]
  simp only [sum_swap e.items o.items]
  rw [sum_swap]
  apply sum_eq
  intro z _
  simp only [sum_right]
  change g z = rs d (fun x => rs e (fun y => (ind (fun w => w=z) (x,y) : Rat))) * g z
  simp only [rs_nat]
  rw [← product_sum d e o (ind (fun w => w=z)),← sz,sz_one]
  simp


def UnitTest (f : Nat → Rat) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

/-- A uniform map to the k-space from a j-dimensional kernel. -/
def lastMap (f : Nat → Rat) (k j : Nat) :=
  avg (matDomain k j) (fun _ => True) (fun N => f (loss N))

def experiment (f : Nat → Rat) (k l c : Nat) :=
  avg (matDomain l c) (fun _ => True) (fun M => lastMap f k (nullity l c M))

def trial (p : Params) (f : Nat → Rat) : Kernel := fun i j u v t =>
  experiment f (p.k j v t) (p.gap i j+p.gap u v) (p.cols j v t)

theorem last_unit {f : Nat → Rat} (hf : UnitTest f) (k : Nat) : UnitTest (lastMap f k) :=
  fun _ => avg_unit _ _ (fun _ _ => hf _)

theorem trial_unit {f : Nat → Rat} (hf : UnitTest f) (p : Params) : Test (trial p f) :=
  fun _ _ _ _ _ => avg_unit _ _ (fun _ _ => last_unit hf _ _)

theorem matrix_prob (r c : Nat) (P : Mat r c → Prop) :
    RelativeFlags.prob (matDomain r c) (fun _ => True) P = MatrixHit.prob r c P := by
  rw [RelativeFlags.prob,sz_full,mat_card,sz,mat_sum]
  simp only [true_and]
  rfl

theorem last_nat (f : Nat → Nat) (k j : Nat) :
    lastMap (fun x => (f x : Rat)) k j = matrixMean k j f := by
  rw [lastMap,avg,sz_full,mat_card,sel_cast,mat_sum]
  simp only [ite_true]
  rfl

def fixed (d : Domain A) (P P' : A → Prop) (b b' k : Nat) (f : Nat → Rat) :=
  avg (prodDomain (predicates d) (predicates d))
    (both (lower d P b) (lower d P' b'))
    (fun z => lastMap f k (sz d (Flags.meet z.1 z.2)).log2)

theorem fixed_unit (d : Domain A) (P P' : A → Prop) (b b' k : Nat) {f : Nat → Rat}
    (hf : UnitTest f) :
    0 ≤ fixed d P P' b b' k f ∧ fixed d P P' b b' k f ≤ 1 :=
  avg_unit _ _ (fun _ _ => last_unit hf _ _)

theorem full_meet (d : Domain A) (h : lower d P b S) (h' : lower d P' b' T) :
    commonRank d (Flags.meet P P') S T = (sz d (Flags.meet S T)).log2 := by
  have he : Flags.meet (Flags.meet S (Flags.meet P P')) (Flags.meet T (Flags.meet P P')) =
      Flags.meet S T := by
    funext a
    apply propext
    constructor
    · exact fun ha => ⟨ha.1.1,ha.2.1⟩
    · rintro ⟨ha,hb⟩
      have hx := And.intro (h.2.2.1 _ ha) (h'.2.2.1 _ hb)
      exact ⟨⟨ha,hx⟩,hb,hx⟩
  rw [commonRank,he]

/-- The cost of removing both full-rank conditions is independent of
the output dimension k and of the choice of the two upper spaces. -/
theorem fixed_error (d : Domain A) (p : Base P) (p' : Base P')
    (wp : ∀ x, P x → W x) (wp' : ∀ x, P' x → W x)
    (hp : sz d P = 2^c) (hp' : sz d P' = 2^c') (hm : sz d (Flags.meet P P') = 2^m)
    (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    Close (fixed d P P' b b' k f) (experiment f k (c-b+(c'-b')) m) (q b+q b') := by
  have mc : m ≤ c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by rw [← hm,← hp];exact sz_mono (fun _ h => h.1))
  have mc' : m ≤ c' := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by rw [← hm,← hp'];exact sz_mono (fun _ h => h.2))
  let o := prodDomain (predicates d) (predicates d)
  let s := both (lower d P b) (lower d P' b')
  let rank (z : (A → Prop) × (A → Prop)) := (sz d (Flags.meet z.1 z.2)).log2
  have hv (z) (hz : s z) : rank z ≤ m := by
    have he : ∀ x, Flags.meet z.1 z.2 x → Flags.meet P P' x :=
      fun _ h => ⟨hz.1.2.2.1 _ h.1,hz.2.2.2.1 _ h.2⟩
    obtain ⟨a,ha,hz'⟩ := InternalBounds.dim_exists d (meet_base hz.1.1 hz.2.1) (meet_base p p') he hm
    unfold rank
    rw [hz',Nat.log2_two_pow]
    exact ha
  have he (E : Nat → Prop) : Close (RelativeFlags.prob o s (fun z => E (rank z)))
      (RelativeFlags.prob (matDomain (c-b+(c'-b')) m) (fun _ => True)
        (fun M => E (nullity _ _ M))) (q b+q b') := by
    have h := common_error d (meet_base p p') p p' (fun _ h => h.1) (fun _ h => h.2)
      wp wp' hm (a := c-m) (b := c'-m)
      (by rw [Nat.add_sub_of_le mc,hp]) (by rw [Nat.add_sub_of_le mc',hp'])
      (show c-b ≤ m+(c-m) by omega) (show c'-b' ≤ m+(c'-m) by omega) E
    rw [show m+(c-m)-(c-b)=b by omega,show m+(c'-m)-(c'-b')=b' by omega] at h
    rw [matrix_prob]
    have eq : RelativeFlags.prob o s (fun z => E (rank z)) =
        commonProb d (Flags.meet P P') P P' b b' E := by
      unfold commonProb joint RelativeFlags.prob
      have heq : (fun z => s z ∧ E (rank z)) =
          (fun z => s z ∧ E (commonRank d (Flags.meet P P') z.1 z.2)) := by
        funext z
        by_cases hs : s z
        · rw [full_meet d hs.1 hs.2]
        · simp [hs]
      rw [heq]
    rw [eq]
    exact h
  exact tv_weighted o _ s _ rank _ hv (fun M _ => (nullity_spec _ _ M).1) he (last_unit hf k)

end
end Dicyclic.KernelLaw

end
section -- MixedChecksArithmetic

/-! Finite checks for the two-column primary types. The Gaussian
moment evaluator uses integer incidence counts. The equality with
the nested rational conditional probabilities is proved below. -/
namespace Dicyclic.MixedChecks

open Dicyclic.Bounds Dicyclic.GaussianProducts Dicyclic.KernelLaw
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def cut (n a b : Nat) (f : Nat → Nat) :=
  sigma (min a b+1) fun h => if b-h ≤ n-a then ways n a b h * f h else 0

def exponent (r c b : Nat) := b*(r-c)+2*r-b-c

def second (r t C d : Nat) :=
  sigma (C+1) (fun B => cut C d B (fun u => 2^(exponent r C B-t*u)))

def first (r t c C L : Nat) :=
  sigma (c+1) fun b => 2^(exponent r c b) * cut c L b (second r t C)

def moment (n m t : Nat) :=
  Flags.gauss n t * sigma (n-t+1) fun a =>
    Flags.gauss (n-t) a * sigma (n-t+1) fun A =>
      cut (n-t) a A (fun j => first (n+m) t (m+a) (m+A) (m+j))

def weights (n m t a b : Nat) :=
  Flags.gauss (n-t) a * Flags.gauss (m+a) b * 2^(exponent (n+m) (m+a) b)

def external (n m : Nat) :=
  sigma (n+1) fun a => sigma (m+a+1) (weights n m 0 a)

def inside (r : Nat) :=
  sigma (r+1) fun c => sigma (c+1) fun b =>
    Flags.gauss r c * Flags.gauss c b * 2^(b*(r-c))

/-- The second dimension b ranges from 0 to n and the first from b to r. -/
def typed (r n : Nat) (f : Nat → Nat → Nat) :=
  sigma (n+1) fun b => sigma (r-b+1) fun e => f (b+e) b

def mult (r n a b : Nat) :=
  if n ≤ r ∧ b ≤ n ∧ b ≤ a ∧ a ≤ r then
    Flags.gauss n b * 2^(b*(r-a))*Flags.gauss (r-b) (a-b) else 0

def idx (r n a b : Nat) := 2^(r+n-(a+b))

def localMass (r n a b : Nat) :=
  typed a b fun i j => mult a b i j * idx r n i j

def mass (r n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, a, b => localMass r n a b ^ 2 - typed a b fun i j =>
      if i+j<a+b then mult a b i j * mass r n k i j else 0

def atType (r n a b : Nat) := mass r n (a+b+1) a b

/-- Recheck the recurrence with the final values at every smaller type.
This tests exact subtraction and divisibility before division. -/
def exceptions (r n : Nat) :=
  typed r n fun a b =>
    if localMass r n a b ^ 2 = typed a b (fun i j => mult a b i j * atType r n i j)
        ∧ atType r n a b % idx r n a b = 0 then 0 else 1

def chains (r n a b : Nat) :=
  mult r n a b + mult r n (a+1) b * mult (a+1) b a b +
    mult r n a (b+1) * mult a (b+1) a b

def good (r n : Nat) :=
  typed r n fun a b => (atType r n a b / idx r n a b)*chains r n a b

def bins (v : List Nat) (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let t := n-k
    let tail := bins v n k
    ((v[t]?.getD 0) - sigma k (fun i => Flags.gauss (t+i+1) t * (tail[i]?.getD 0))) :: tail

def gaussian (n : Nat) (h : List Nat) (t : Nat) :=
  sigma (n+1) fun j => Flags.gauss j t * (h[j]?.getD 0)

def success (n : Nat) (h : List Nat) :=
  sigma (n+1) fun j => (h[j]?.getD 0) * 2^(n-j)

def factor : Nat → Int
  | 0 => 1
  | j+1 => factor j * (1-2^(j+1))

/-- The Newton evaluation at 1/2 is multiplied by 2^n. -/
def newtonSum (n : Nat) (v : List Nat) : Nat → Int
  | 0 => 0
  | j+1 => newtonSum n v j + ((v[j]?.getD 0) : Int)*factor j * 2^(n-j)

open Dicyclic.Tails

def S (n : Nat) (f : Nat → Rat) := sum (unsigned n) f
def meet (n a b : Nat) (f : Nat → Rat) :=
  S (min a b) fun h => if b-h ≤ n-a then chance n a b h * f h else 0

def conditional (t N m c b C B : Nat) :=
  meet N (c-m) (C-m) fun j => meet c (j+m) b fun d => meet C d B fun u => q (t*u)

def rationalMoment (n m t : Nat) :=
  (Flags.gauss n t : Rat) *
    S (n-t) (fun a => S (m+a) (fun b =>
      S (n-t) (fun A => S (m+A) (fun B =>
        (weights n m t a b : Rat) * weights n m t A B *
        conditional t (n-t) m (m+a) b (m+A) B))))

theorem sigma_cast (n : Nat) (f : Nat → Nat) :
    (sigma (n+1) f : Rat) = S n (fun a => (f a : Rat)) := by
  induction n with
  | zero => simp [sigma,S,unsigned,sum,Rat.add_zero]
  | succ n ih =>
    rw [sigma,Rat.natCast_add,ih]
    unfold S
    rw [unsigned,sum,Rat.add_comm]

theorem S_eq (n : Nat) {f g : Nat → Rat} (h : ∀ i, i ≤ n → f i=g i) : S n f = S n g :=
  sum_eq _ fun i hi => h i (((unsigned_list n).2 i).mp hi)

theorem meet_eq (n a b : Nat) {f g : Nat → Rat} (h : ∀ i, i ≤ b → f i=g i) :
    meet n a b f = meet n a b g := by
  apply S_eq
  intro i hi
  rw [h i (Nat.le_min.mp hi).2]

theorem cut_cast (n a b : Nat) (f : Nat → Nat) (hb : b ≤ n) :
    (cut n a b f : Rat) = (Flags.gauss n b : Rat)*meet n a b (fun h => (f h : Rat)) := by
  rw [cut,sigma_cast,meet,S,S,← sum_left]
  apply sum_eq
  intro i _
  split
  · rw [chance,Rat.natCast_mul,← Rat.mul_assoc,Rat.mul_comm _ (_ / _),
      Rat.div_mul_cancel (Rat.ne_of_gt (positive hb))]
  · simp

theorem second_cast (r t C d : Nat) (h : C+t ≤ r) :
    (second r t C d : Rat) =
      S C (fun B => ((Flags.gauss C B : Rat)*((2^(exponent r C B) : Nat):Rat)) *
        meet C d B (fun u => q (t*u))) := by
  rw [second,sigma_cast]
  apply S_eq
  intro B hb
  rw [cut_cast _ _ _ _ hb,Rat.mul_assoc]
  apply congrArg ((Flags.gauss C B : Rat) * ·)
  unfold meet S
  rw [← sum_left]
  apply sum_eq
  intro u hu
  split
  · have hu' := (Nat.le_min.mp (((unsigned_list _).2 u).mp hu)).2
    have ht := Nat.mul_le_mul (show t ≤ r-C by omega) hu'
    rw [Nat.mul_comm (r-C)] at ht
    have hle : t*u ≤ exponent r C B := by unfold exponent; omega
    have he : ((2^(exponent r C B) : Nat):Rat) * q (t*u) =
        ((2^(exponent r C B - t*u) : Nat):Rat) := by
      rw [show (2^(exponent r C B) : Nat) = 2^(exponent r C B-t*u)*2^(t*u) by
        rw [← Nat.pow_add,Nat.sub_add_cancel hle],Rat.natCast_mul,Rat.mul_assoc,
        q_clear,Rat.mul_one]
    dsimp only
    rw [← he];grind
  · rw [Rat.mul_zero]


theorem S_left (n : Nat) (w : Rat) (f : Nat → Rat) :
    w*S n f = S n (fun i => w*f i) := (sum_left _ _ _).symm

theorem S_swap (n m : Nat) (f : Nat → Nat → Rat) :
    S n (fun a => S m (f a)) = S m (fun b => S n (fun a => f a b)) := sum_swap _ _ _

theorem meet_left (n a b : Nat) (w : Rat) (f : Nat → Rat) :
    meet n a b (fun i => w*f i) = w*meet n a b f := by
  rw [meet,meet,S_left]
  apply S_eq
  intro i _
  split <;> grind

theorem meet_S (n a b c : Nat) (f : Nat → Nat → Rat) :
    meet n a b (fun i => S c (f i)) = S c (fun j => meet n a b (fun i => f i j)) := by
  unfold meet
  rw [S_swap c]
  apply S_eq
  intro i _
  by_cases h : b-i ≤ n-a
  · simp only [ite_eq_left h,S_left]
  simp only [ite_eq_right h,S,sum_zero]

def inner (r c b : Nat) := (Flags.gauss c b : Rat)*((2^(exponent r c b) : Nat):Rat)

theorem first_cast (r t c C L : Nat) (hc : C+t ≤ r) :
    (first r t c C L : Rat) =
    S c (fun b => inner r c b * S C (fun B => inner r C B *
      meet c L b (fun d => meet C d B (fun u => q (t*u))))) := by
  rw [first,sigma_cast]
  apply S_eq
  intro b hb
  rw [Rat.natCast_mul,cut_cast _ _ _ _ hb]
  simp only [second_cast r t C _ hc,meet_S,meet_left,inner]
  rw [← Rat.mul_assoc,Rat.mul_comm _ (Flags.gauss c b : Rat)]

/-- Equality to the rational moment computed by limits.external_moments
at arguments (n+m, m), with the same ranges and three intersection laws. -/
theorem moment_cast (n m t : Nat) (ht : t ≤ n) :
    (moment n m t : Rat) = rationalMoment n m t := by
  rw [moment,Rat.natCast_mul,sigma_cast,rationalMoment]
  apply congrArg ((Flags.gauss n t : Rat) * ·)
  apply S_eq
  intro a _
  rw [Rat.natCast_mul,sigma_cast,S_left,S_swap (m+a) (n-t)]
  apply S_eq
  intro A hA
  rw [cut_cast _ _ _ _ hA]
  have hc : m+A+t ≤ n+m := by omega
  simp only [first_cast _ _ _ _ _ hc,meet_S,meet_left,S_left]
  apply S_eq
  intro b _
  apply S_eq
  intro B _
  simp only [conditional,Nat.add_comm m,inner,weights,Rat.natCast_mul]
  grind


def Sample.histogram (x : Sample) := bins x.moments x.n (x.n+1)

def Sample.momentOK (x : Sample) : Prop :=
  x.moments = (List.range (x.n+1)).map (moment x.n x.m) ∧ x.mass = external x.n x.m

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

def Degree.matches (y : Degree) (x : Sample) : Prop :=
  x.n+x.m=y.r ∧ x.m=y.m ∧ y.total = inside y.r + x.mass ∧
  y.count = typed y.r y.r (mult y.r y.r) + x.outside ∧
  y.total = y.count ∧ 0 < y.total ∧ 0 < y.denominator ∧ 0 < y.den ∧
  y.numerator * y.total^2 + y.denominator*x.mass^2 =
    y.denominator*(y.total^2 + x.good) ∧
  y.num * y.count^2 + y.den*x.outside^2 = y.den*(y.count^2 + x.good) ∧
  y.numerator = y.num ∧ y.denominator = y.den

instance (x : Sample) : Decidable x.momentOK := by unfold Sample.momentOK;infer_instance
instance (x : Sample) : Decidable x.typesOK := by unfold Sample.typesOK;infer_instance
instance (x : Sample) : Decidable x.binsOK := by unfold Sample.binsOK;infer_instance
instance (y : Degree) (x : Sample) : Decidable (y.matches x) := by unfold Degree.matches;infer_instance

end Dicyclic.MixedChecks

end
namespace Dicyclic.MixedChecks
open scoped Classical
noncomputable section
def pack (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => if P k then pack P k ||| 2^k else pack P k
end
end Dicyclic.MixedChecks
