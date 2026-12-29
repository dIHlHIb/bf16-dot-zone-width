import NearCell
/- AI-written, no human review. Recovery in the presence of cancellation. -/
namespace Zones

theorem near {x y z : Term} {A B : Nat} (ht : Triple x y z)
    (xy : y.n ≤ x.n) (yz : z.n ≤ y.n) (ca : 35 ≤ A) (cb : 60 ≤ B)
    (u : x.n-y.n ≤ 34) : Agree (exactSum x y z) (readout A B x y z) := by
  have eq : min (x.n-y.n) A = x.n-y.n := Nat.min_eq_left (by omega)
  have f : x.n-y.n + (y.n-z.n) = x.n-z.n := by omega
  have e : x.n-(x.n-y.n) = y.n := by omega
  simp only [exactSum, readout, cut, eq, f]
  by_cases no : x.n-z.n ≤ B
  · rw [Nat.min_eq_left no]
    simp only [packed, e, show x.n-(x.n-z.n) = z.n by omega, Nat.sub_self,
      show p 0 = 1 from rfl, Int.ediv_one, ite_self, Term.val]
    exact same _
  rw [Nat.min_eq_right (by omega : B ≤ x.n-z.n)]
  have n : 61 ≤ x.n := by omega
  have k : z.n ≤ x.n-B := by omega
  have g : p (x.n-34) ∣ x.val+y.val :=
    Int.dvd_add (grid x.q (Nat.sub_le _ _)) (grid y.q (by omega))
  have hm := members ht
  have v := Term.limit hm.2.2
  have a : mag z.val < p (x.n+25-B) :=
    Int.lt_of_lt_of_le (small (n:=z.n) v) (mono (by omega))
  have b : mag (z.q*p (x.n-B)) < p (x.n+25-B) :=
    Int.lt_of_lt_of_le (small (n:=x.n-B) v) (mono (by omega))
  have ident : packed x y z (x.n-y.n) B = (x.val+y.val)+z.q*p (x.n-B) := by
    unfold packed
    rw [e, ← Int.add_assoc]
    rfl
  rw [← Int.add_assoc]
  simp only [ident, Nat.sub_self, show p 0 = 1 from rfl, Int.ediv_one, ite_self]
  by_cases nz : x.val+y.val = 0
  · rw [nz, Int.zero_add, Int.zero_add, if_pos b, show x.n-z.n-B = x.n-B-z.n by omega,
       undo k]
    exact same _
  have d : x.n+25-B+1 ≤ x.n-34 := by omega
  have largeT := onGrid (Int.dvd_trans (dvdP d) g) nz b
  rw [if_neg (Int.not_lt.mpr largeT)]
  have l := mono (show x.n+25-B ≤ x.n-34 by omega)
  apply cell g (Int.lt_of_lt_of_le a l) (Int.lt_of_lt_of_le b l) (shrink k)
  by_cases special : x.n = 126
  · left; omega
  · right
    exact Int.le_trans (room (by omega)) (pref xy n hm.1 hm.2.1 special nz)

end Zones
