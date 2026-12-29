import Sign
/- AI-written, no human review. What a shortened last gap can change. -/
namespace Zones
set_option maxHeartbeats 23000

theorem tail {A B c t : Nat} {x y z : Term} (ht : Triple x y z)
    (xy : y.n ≤ x.n) (yz : z.n ≤ y.n) (hx : x.n ≤ 380)
    (ab : A ≤ B) (caps : Safe A B) (hc : c = min (x.n-y.n) A)
    (he : t = min (c+(y.n-z.n)) B) :
    Side (y.val+z.val) (y.q*p (x.n-c)+z.q*p (x.n-t)) := by
  unfold Term.val
  have c1 : c ≤ x.n-y.n := hc ▸ Nat.min_le_left _ _
  have c2 : c ≤ A := hc ▸ Nat.min_le_right _ _
  clear hc
  by_cases h : t = c+(y.n-z.n)
  · have a : x.n-c = y.n+(x.n-y.n-c) := by omega
    have b : x.n-t = z.n+(x.n-y.n-c) := by omega
    rw [a,b]
    exact common
  by_cases hz : z.q=0
  · have e := common (a:=y.q) (b:=z.q) (i:=y.n) (j:=z.n) (d:=x.n-y.n-c)
    rw [show x.n-c = y.n+(x.n-y.n-c) by omega]
    simpa only [hz, Int.zero_mul, Int.add_zero] using e
  have ym := (members ht).2.1
  have bm := Term.limit (members ht).2.2
  have tc : t < c+(y.n-z.n) := by omega
  have tb : t = B := by omega
  clear h he
  have hp := caps.2.1

  by_cases bound : x.n-y.n ≤ 254
  · have hh : c ≤ min A 254 := Nat.le_min.mpr ⟨c2, by omega⟩
    have gg : c+25 ≤ t := Nat.le_trans (Nat.add_le_add_right hh _) (tb.symm ▸ hp)
    clear hh hp
    clear ht
    apply dominant (Term.nonzero ym (by omega)) bm <;> omega
  clear hp
  rcases ht with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩
  · have := a.1
    have hq := caps.2.2
    have ca : c ≤ 370 := by omega
    have hh := Nat.le_min.mpr ⟨c2,ca⟩
    have gg : c+9 ≤ t := Nat.le_trans (Nat.add_le_add_right hh _) (tb.symm ▸ hq)
    clear hh hq
    apply dominant (b.2.2.1 (by omega)) bm <;> omega
  · have nz : y.q ≠ 0 := by
      intro eq
      have := b.2.2.2.2 eq
      omega
    have := b.2.2.1 nz
    omega
  · have := d.2.2.1 hz
    omega

end Zones
