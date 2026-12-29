import FarCell
/- AI-written, no human review. Large-gap decoder. -/
namespace Zones
set_option maxHeartbeats 32000

theorem far {x y z : Term} {A B : Nat} (ht : Triple x y z)
    (xy : y.n ≤ x.n) (yz : z.n ≤ y.n) (ab : A ≤ B) (caps : Safe A B)
    (u : x.n-y.n ≥ 35) : Agree (exactSum x y z) (readout A B x y z) := by
  let c := min (x.n-y.n) A
  let t := min (c+(y.n-z.n)) B
  have lo := caps.1
  have cc : 35 ≤ c ∧ c ≤ A ∧ c ≤ x.n-y.n := by unfold c; omega
  have tt : c ≤ t := by unfold t; omega
  have hm := members ht
  have ym := Term.limit hm.2.1
  have zm := Term.limit hm.2.2
  have r := shortTail ym zm (k:=x.n-9) (i:=y.n) (j:=z.n) (by omega) yz
  have s := shortTail ym zm (k:=x.n-9) (i:=x.n-c) (j:=x.n-t) (by omega) (by omega)
  have xp : p (x.n-9+1) ≤ mag x.val :=
    Int.le_trans (mono (by omega)) (large (n:=x.n) (Term.nonzero hm.1 (by omega)))
  have m : p (x.n-9) ≤ mag (packed x y z c t) := (direct r s xp).2
  have d₁ := Int.le_trans (mono (show x.n+26-A ≤ x.n-9 by omega)) m
  have d₂ := Int.le_trans (mono (show x.n+25-B ≤ x.n-9 by omega)) m
  have e : readout A B x y z = packed x y z c t := by
    unfold readout cut
    exact (if_neg (Int.not_lt.mpr d₂)).trans (if_neg (Int.not_lt.mpr d₁))
  rw [e]
  exact farCell hm.1 (by omega) r s (fun h => tail ht xy yz h ab caps rfl rfl)

end Zones
