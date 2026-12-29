import Barriers
/- AI-written, no human review. Loss of a guard on crossing a binade. -/
namespace Zones

theorem encode {i j k : Nat} {q : Int} (h : p k = q) (e : i=j+k) :
    q * p j = p i := by rw [e, step, h, Int.mul_comm]

namespace Borrow

def x : Term := ⟨253,65536⟩
def y : Term := ⟨152,-25690112⟩
def z : Term := ⟨152,-12582912⟩

theorem legal : Inputs x y z := by
  refine Or.inr (Or.inr ⟨?_,?_,?_⟩)
  · exact ⟨0,253,1,128,by unfold Factor; decide⟩
  · exact ⟨76,76,224,224,by unfold Factor; decide⟩
  · unfold Addend; decide

theorem lead : x.val = p 269 := encode (k:=16) (by decide) rfl

theorem above : mid < exactSum x y z := by
  have h : p (152+26) ≤ p 244 := mono (by decide)
  rw [step, show p 26 = 67108864 by decide] at h
  have := pos 152
  unfold exactSum mid
  rw [lead]
  change p 269 - p 244 < p 269 + (-25690112*p 152 + -12582912*p 152)
  omega

theorem need {A B : Nat} (ab : A ≤ B) (c : Correct A B) : 35 ≤ A := by
  apply Nat.le_of_not_gt
  intro a
  have eq : cut A B x y z = (A,A) := by
    change (min 101 A, min (min 101 A + 0) B) = (A,A)
    rw [Nat.min_eq_right (show A ≤ 101 by omega), Nat.add_zero, Nat.min_eq_left ab]
  have bound : readout A B x y z < mid := by
    apply upper _ midPos
    rw [eq]
    simp only [packed, lead]
    change p 269 + (-25690112*p (253-A) + -12582912*p (253-A)) < p 269 - p 244
    have d := mono (show 219 ≤ 253-A by omega)
    have g : p 244 = p 219 * 33554432 := by
      rw [← show p 25 = 33554432 by decide, ← step]
    have := pos 219
    omega
  have h := (c x y z legal (by decide) (by decide) mid midFence).1
  have := above
  omega

end Borrow
end Zones
