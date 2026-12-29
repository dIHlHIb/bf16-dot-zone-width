import Suffices
/- AI-written, no human review. Three binary32 decision thresholds. -/
namespace Zones

theorem fenceOf {w : Int} {d : Nat}
    (top : mag w ≤ p 403) (h : 124 ≤ d) (g : p d ∣ w)
    (u : mag w < p (d+25)) : Fence w := by
  refine ⟨top, Int.dvd_trans (dvdP h) g, ?_⟩
  intro k hk
  have kd : k ≤ d := by
    apply Nat.le_of_not_gt
    intro h'
    have := Int.le_trans (mono (show d+25 ≤ k+24 by omega)) hk
    omega
  exact Int.dvd_trans (dvdP kd) g

theorem powFence (i : Nat) (lo : 124 ≤ i) (hi : i ≤ 403) : Fence (p i) := by
  have h : mag (p i) = p i := by have := pos i; unfold mag; omega
  apply fenceOf (d:=i) _ lo (Int.dvd_refl _) _
  · rw [h]; exact mono hi
  · rw [h]
    have l := mono (show i+1 ≤ i+25 by omega)
    rw [twice] at l
    have := pos i
    omega

def mid : Int := p 269 - p 244

theorem midPos : 0 < mid := by
  have h := mono (by decide : 244+1 ≤ 269)
  rw [twice] at h
  have := pos 244
  unfold mid
  omega

theorem midFence : Fence mid := by
  have h : mag mid < p 269 := by
    have e := midPos
    have := pos 244
    unfold mid mag at *
    omega
  exact fenceOf (d:=244) (Int.le_trans (Int.le_of_lt h) (mono (by decide)))
    (by decide) (Int.dvd_sub (dvdP (by decide)) (Int.dvd_refl _)) h

theorem before {s w : Int} (h : s < w) (u : 0 < w) (n : Nat) : s / p n < w := by
  have p1 : 1 ≤ p n := pos n
  have h' := Int.mul_le_mul_of_nonneg_left p1 (Int.le_of_lt u)
  rw [Int.mul_one] at h'
  exact (Int.ediv_lt_iff_lt_mul (pos n)).mpr (Int.lt_of_lt_of_le h h')

theorem upper {x y z : Term} {A B : Nat} {w : Int}
    (h : packed x y z (cut A B x y z).1 (cut A B x y z).2 < w)
    (u : 0 < w) : readout A B x y z < w := by
  unfold readout
  cases e : cut A B x y z with
  | mk c t =>
    rw [e] at h
    dsimp only at *
    split
    · exact before h u _
    · split
      · exact before h u _
      · exact h

end Zones
