import Reversal
/- AI-written, no human review. Discard the middle exponent correction.
   At the last zone, only the uncapped high-to-low gap is needed. -/
namespace Zones
set_option maxHeartbeats 26000

def simple (A B : Nat) (x y z : Term) : Int :=
  let (c,t) := cut A B x y z
  let s := packed x y z c t
  if mag s < p (x.n+25-B) then s / p (x.n-z.n-B) else s

theorem high {x y z : Term} {c t : Nat} (ht : Triple x y z)
    (c1 : c ≥ 35) (c2 : c ≤ x.n-y.n) (t1 : c ≤ t) :
    p (x.n-9) ≤ mag (packed x y z c t) := by
  have m := members ht
  have v := shortTail (Term.limit m.2.1) (Term.limit m.2.2)
    (k:=x.n-9) (i:=x.n-c) (j:=x.n-t) (by omega) (by omega)
  have a : p (x.n-9+1) ≤ mag x.val :=
    Int.le_trans (mono (by omega)) (large (n:=x.n) (Term.nonzero m.1 (by omega)))
  exact (direct v v a).1

theorem decoder {x y z : Term} {A B : Nat} (m : Inputs x y z) (xy : y.n ≤ x.n)
    (yz : z.n ≤ y.n) (ab : A ≤ B) (ca : 35 ≤ A) :
    simple A B x y z = readout A B x y z := by
  unfold simple readout
  generalize e : cut A B x y z = ct
  obtain ⟨c,t⟩ := ct
  dsimp only
  simp only [cut, Prod.mk.injEq] at e
  obtain ⟨ec,et⟩ := e
  by_cases h : x.n-y.n ≤ A

  · have a : x.n-y.n-c = 0 := by omega
    rw [Nat.min_eq_left h] at ec
    have b : x.n-z.n-t = x.n-z.n-B := by omega
    simp only [a,b,show p 0 = 1 from rfl, Int.ediv_one, ite_self]
  · have r : c = A := by omega
    have l : c ≤ t := by omega
    clear ec et
    have g := high (c:=c) m.sound (by omega) (by omega) l
    have f := Int.le_trans (mono (show x.n+25-B ≤ x.n-9 by omega)) g
    have s := Int.le_trans (mono (show x.n+26-A ≤ x.n-9 by omega)) g
    simp only [if_neg (Int.not_lt.mpr f), if_neg (Int.not_lt.mpr s)]

theorem simple_correct (x y z : Term) (h : Inputs x y z)
    (xy : y.n ≤ x.n) (yz : z.n ≤ y.n) :
    Agree (exactSum x y z) (simple 35 60 x y z) := by
  rw [decoder h xy yz (by decide) (by decide)]
  exact least_layout x y z h xy yz

#print axioms simple_correct
end Zones
