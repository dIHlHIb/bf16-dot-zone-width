import Std

/- AI-written, no human review. Units throughout are 2^(-275).
   n = E + 251. q is a signed integer in the common 25-position slot. -/
namespace Zones

def p (i : Nat) : Int := 2^i

theorem pos (i : Nat) : 0 < p i := Int.pow_pos (by decide)

theorem step (i j : Nat) : p (i+j) = p i * p j := by
  unfold p
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ _ j, Int.mul_assoc]

theorem mono {i j : Nat} (h : i ≤ j) : p i ≤ p j := by
  induction h with
  | refl => exact Int.le_refl _
  | @step j _ ih =>
    rw [step j 1]
    have : p 1 = 2 := rfl
    rw [this]
    have := pos j
    omega

theorem dvdP {i j : Nat} (h : i ≤ j) : p i ∣ p j := by
  exact ⟨p (j-i), by rw [← step, Nat.add_sub_of_le h]⟩

def mag (v : Int) : Int := v.natAbs

theorem small {v : Int} {n k : Nat} (h : mag v < p k) :
    mag (v * p n) < p (n+k) := by
  rw [step]
  have h1 := Int.mul_lt_mul_of_pos_left (show v < p k by unfold mag at h; omega) (pos n)
  have h2 := Int.mul_lt_mul_of_pos_left (show -v < p k by unfold mag at h; omega) (pos n)
  rw [Int.mul_neg] at h2
  rw [Int.mul_comm v]
  unfold mag
  omega

theorem large {v : Int} {n k : Nat} (h : p k ≤ mag v) :
    p (n+k) ≤ mag (v * p n) := by
  rw [step, Int.mul_comm v]
  unfold mag at *
  rcases show p k ≤ v ∨ p k ≤ -v by omega with a|a
  · have := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt (pos n)); omega
  · have := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt (pos n))
    rw [Int.mul_neg] at this
    omega

theorem apart {a b q : Int} (da : q ∣ a) (db : q ∣ b) (h : a ≠ b) :
    q ≤ mag (a-b) := by
  have d := Int.dvd_sub da db
  unfold mag
  by_cases h' : a > b
  · have := Int.le_of_dvd (show 0 < a-b by omega) d; omega
  · have := Int.le_of_dvd (show 0 < -(a-b) by omega) (Int.dvd_neg.mpr d); omega

def Side (a b : Int) : Prop := (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0)

def Fence (w : Int) : Prop :=
  mag w ≤ p 403 ∧ p 124 ∣ w ∧ ∀ k, p (k+24) ≤ mag w → p k ∣ w

def Agree (a b : Int) : Prop := ∀ w, Fence w → Side (a-w) (b-w)

theorem same (a : Int) : Agree a a := by intro w _; exact ⟨Iff.rfl, Iff.rfl⟩

theorem cell {x y z : Int} {k : Nat}
    (dx : p k ∣ x) (hy : mag y < p k) (hz : mag z < p k) (sg : Side y z)
    (size : k ≤ 124 ∨ p (k+24) + p k ≤ mag x) :
    Agree (x+y) (x+z) := by
  intro w hw
  by_cases he : x=w
  · unfold Side at *
    omega
  have sep : p k ≤ mag (x-w) := by
    apply Or.elim size
    · intro h; exact apart dx (Int.dvd_trans (dvdP h) hw.2.1) he
    · intro h
      by_cases big : p (k+24) ≤ mag w
      · exact apart dx (hw.2.2 k big) he
      · unfold mag at *
        omega
  unfold mag at *
  unfold Side
  omega

structure Term where
  n : Nat
  q : Int
  deriving Repr

def Term.val (x : Term) : Int := x.q * p x.n

def Term.prod (x : Term) : Prop :=
  x.n ≤ 506 ∧ mag x.q < p 25 ∧ (x.n ≥ 1 → p 16 ≤ mag x.q) ∧
  (x.n ≥ 381 → p 23 ≤ mag x.q)

def Term.acc (x : Term) : Prop :=
  x.n ≤ 379 ∧ mag x.q < p 24 ∧ (x.q ≠ 0 → 126 ≤ x.n) ∧
  (x.n ≥ 127 → p 23 ≤ mag x.q) ∧ (x.q = 0 → x.n = 0)

def Triple (x y z : Term) : Prop :=
  (x.acc ∧ y.prod ∧ z.prod) ∨ (x.prod ∧ y.acc ∧ z.prod) ∨ (x.prod ∧ y.prod ∧ z.acc)

def Safe (A B : Nat) : Prop :=
  35 ≤ A ∧ min A 254 + 25 ≤ B ∧ min A 370 + 9 ≤ B

def cut (A B : Nat) (x y z : Term) : Nat × Nat :=
  let c := min (x.n-y.n) A
  (c, min (c+(y.n-z.n)) B)

def packed (x y z : Term) (c t : Nat) : Int :=
  x.val + (y.q * p (x.n-c) + z.q * p (x.n-t))

def readout (A B : Nat) (x y z : Term) : Int :=
  let (c,t) := cut A B x y z
  let s := packed x y z c t
  if mag s < p (x.n+25-B) then s / p (x.n-z.n-t)
  else if mag s < p (x.n+26-A) then s / p (x.n-y.n-c)
  else s

def exactSum (x y z : Term) := x.val + (y.val + z.val)

end Zones
