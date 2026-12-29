import Tail
/- AI-written, no human review. Large first gap. -/
namespace Zones
set_option maxHeartbeats 40000

theorem direct {k : Nat} {x y z : Int} (yq : mag y < p k) (zq : mag z < p k)
    (h : p (k+1) ≤ mag x) :
    p k ≤ mag (x+y) ∧ p k ≤ mag (x+z) := by
  rw [twice] at h
  unfold mag at *
  omega

theorem beyond {x y z : Int} {m k : Nat} (hx : p (m+1) ≤ mag x)
    (hk : p (k+1) ≤ mag x) (hy : mag y < p k) (hz : mag z < p k)
    (w : Int) (d : mag w ≤ p m) : Side (x+y-w) (x+z-w) := by
  rw [twice] at hx hk
  unfold Side
  unfold mag at *
  omega

theorem farCell {x : Term} {y z : Int} (ht : x.prod ∨ x.acc) (n : 35 ≤ x.n)
    (hy : mag y < p (x.n-9)) (hz : mag z < p (x.n-9))
    (s : x.n ≤ 380 → Side y z) :
    Agree (x.val+y) (x.val+z) := by
  by_cases big : x.n ≥ 381
  · have h := large (n:=x.n) (Term.huge ht big)
    -- The prefix alone clears 2^128 by at least one bit.
    have b : p 404 ≤ mag x.val :=
      Int.le_trans (mono (by omega)) h
    have j : p (x.n-9+1) ≤ mag x.val := Int.le_trans (mono (by omega)) h
    exact fun w hw => beyond (m:=403) b j hy hz w hw.1
  apply cell (x:=x.val) (k:=x.n-9) (grid x.q (Nat.sub_le x.n 9)) hy hz (s (by omega))
  by_cases a : x.n = 126
  · left; omega
  · right
    exact Int.le_trans (room (by omega))
      (large (n:=x.n) (Term.normal ht (by omega) a))

end Zones
