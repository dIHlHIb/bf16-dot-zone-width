import Inputs
import Far
import Near
/- AI-written, no human review. Both routes meet at comparison with fences. -/
namespace Zones

def Correct (A B : Nat) : Prop :=
  ∀ x y z, Inputs x y z → y.n ≤ x.n → z.n ≤ y.n →
    Agree (exactSum x y z) (readout A B x y z)

theorem sufficient {A B : Nat} (ab : A ≤ B) (caps : Safe A B) :
    Correct A B := by
  intro x y z ht xy yz
  by_cases h : 35 ≤ x.n-y.n
  · exact far ht.sound xy yz ab caps h
  · have a := caps.1
    have b := caps.2.1
    exact near ht.sound xy yz a (by omega) (by omega)

theorem least_layout : Correct 35 60 := sufficient (by decide) (by unfold Safe; decide)
theorem archived_layout : Correct 35 69 := sufficient (by decide) (by unfold Safe; decide)
#print axioms least_layout
end Zones
