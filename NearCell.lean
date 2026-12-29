import Sign
/- AI-written, no human review. Separation after partial cancellation. -/
namespace Zones

theorem pref {x y : Term} (xy : y.n ≤ x.n) (n : 61 ≤ x.n)
    (mx : x.prod ∨ x.acc) (my : y.prod ∨ y.acc) (a : x.n ≠ 126)
    (nz : x.val+y.val ≠ 0) : p (x.n-9) ≤ mag (x.val+y.val) := by
  by_cases h : x.n-y.n ≤ 9
  · have g : p (x.n-9) ∣ x.val+y.val :=
      Int.dvd_add (grid x.q (Nat.sub_le _ _)) (grid y.q (by omega))
    simpa using (apart g (Int.dvd_zero _) nz)
  · have e : p (x.n-9+25) ≤ mag x.val :=
      Int.le_trans (mono (by omega)) (large (n:=x.n) (Term.normal mx (by omega) a))
    have f : mag y.val < p (x.n-9+24) :=
      Int.lt_of_lt_of_le (small (n:=y.n) (Term.limit my)) (mono (by omega))
    have d := room (Nat.le_refl (x.n-9+25))
    unfold mag at *
    omega

theorem shrink {v : Int} {i j : Nat} (h : i ≤ j) : Side (v*p i) (v*p j) := by
  have e := common (a:=v) (b:=0) (i:=i) (j:=i) (d:=j-i)
  simpa only [Int.zero_mul, Int.add_zero, Nat.add_sub_of_le h] using e

theorem undo {a : Int} {i j : Nat} (h : i ≤ j) :
    (a*p j) / p (j-i) = a*p i := by
  have e : a*p j = a*p i * p (j-i) := by
    rw [Int.mul_assoc, ← step, Nat.add_sub_of_le h]
  rw [e]
  exact Int.mul_ediv_cancel _ (by have := pos (j-i); omega)

theorem onGrid {a b : Int} {k : Nat} (g : p (k+1) ∣ a) (nz : a≠0)
    (h : mag b < p k) : p k ≤ mag (a+b) := by
  have m : p (k+1) ≤ mag a := by simpa using apart g (Int.dvd_zero _) nz
  rw [twice] at m
  unfold mag at *
  omega

end Zones
