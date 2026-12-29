import Borrow
/- AI-written, no human review. Sign reversal of the low correction. -/
namespace Zones
set_option maxRecDepth 3000

theorem bigger {x y z : Term} {A B j : Nat} (ab : A ≤ B) (a : 35 ≤ A)
    (e : x.val = p j) (h : x.n ≤ j) (c t : Nat) (eq : cut A B x y z = (c,t))
    (posTail : 0 < y.q*p (x.n-c) + z.q*p (x.n-t)) : p j < readout A B x y z := by
  have g : p j < packed x y z c t := by unfold packed; rw [e]; omega
  have m : p j < mag (packed x y z c t) := by unfold mag; omega
  have first := Int.le_trans (mono (show x.n+25-B ≤ j by omega)) (Int.le_of_lt m)
  have second := Int.le_trans (mono (show x.n+26-A ≤ j by omega)) (Int.le_of_lt m)
  simp only [readout, eq, if_neg (Int.not_lt.mpr first), if_neg (Int.not_lt.mpr second)]
  exact g

theorem reversal {x y z : Term} {A B j d : Nat} (legal : Inputs x y z)
    (xy : y.n ≤ x.n) (yz : z.n ≤ y.n) (ab : A ≤ B) (a : 35 ≤ A)
    (e : x.val = p j) (h : x.n ≤ j) (lo : 124 ≤ j) (hi : j ≤ 403)
    (under : y.val+z.val < 0)
    (gap : d < y.n-z.n)
    (over : ∀ i k, i ≤ k+d → 0 < y.q*p i + z.q*p k)
    (correct : Correct A B) :
    min A (x.n-y.n) + (d+1) ≤ B := by
  apply Nat.le_of_not_gt
  intro bad
  let c := min (x.n-y.n) A
  have b : B ≤ c+d := by unfold c; omega
  have eq : cut A B x y z = (c,B) := by
    unfold cut
    change (c, min (c+(y.n-z.n)) B) = _
    rw [Nat.min_eq_right (by omega : B ≤ c+(y.n-z.n))]
  have g := bigger ab a e h c B eq (over _ _ (by omega))
  have smallSum : exactSum x y z < p j := by unfold exactSum; rw [e]; omega
  have := (correct x y z legal xy yz (p j) (powFence j lo hi)).1
  omega

theorem need₂ {A B : Nat} (ab : A ≤ B) (c : Correct A B) :
    min A 254 + 25 ≤ B := by
  let x : Term := ⟨380,8388608⟩
  let y : Term := ⟨126,-1⟩
  let z : Term := ⟨96,18874368⟩
  have valid : Inputs x y z := by
    refine Or.inr (Or.inl ⟨?_,?_,?_⟩)
    · exact ⟨190,190,128,128,by unfold Factor; dsimp only [x]; decide⟩
    · unfold Addend; dsimp only [y]; decide
    · exact ⟨48,48,192,192,by unfold Factor; dsimp only [z]; decide⟩
  apply reversal (x:=x) (y:=y) (z:=z) (d:=24) (j:=403) valid (by dsimp only [x,y,z]; decide)
    (by dsimp only [x,y,z]; decide) ab (Borrow.need ab c) (encode (k:=23) (by decide) rfl)
    (by dsimp only [x,y,z]; decide) (by decide) (by decide) _ (by dsimp only [x,y,z]; decide) _ c
  · change -1 * p 126 + 18874368 * p 96 < 0
    have h : p 126 = p 96 * 1073741824 := by
      rw [← show p 30 = 1073741824 by decide, ← step]
    have := pos 96
    omega
  · intro i k a
    have b := mono a
    rw [step, show p 24 = 16777216 by decide] at b
    have := pos k
    change 0 < -1*p i + 18874368*p k
    omega

theorem need₃ {A B : Nat} (ab : A ≤ B) (c : Correct A B) :
    min A 370 + 9 ≤ B := by
  let x : Term := ⟨379,8388608⟩
  let y : Term := ⟨9,-65536⟩
  let z : Term := ⟨0,18874368⟩
  have valid : Inputs x y z := by
    refine Or.inl ⟨?_,?_,?_⟩
    · unfold Addend; dsimp only [x]; decide
    · exact ⟨0,9,1,128,by unfold Factor; dsimp only [y]; decide⟩
    · exact ⟨0,0,192,192,by unfold Factor; dsimp only [z]; decide⟩
  apply reversal (x:=x) (y:=y) (z:=z) (d:=8) (j:=402) valid (by dsimp only [x,y,z]; decide)
    (by dsimp only [x,y,z]; decide) ab (Borrow.need ab c) (encode (k:=23) (by decide) rfl)
    (by dsimp only [x,y,z]; decide) (by decide) (by decide) _ (by dsimp only [x,y,z]; decide) _ c
  · dsimp only [x,y,z]; decide
  · intro i k a
    have b := mono a
    rw [step, show p 8 = 256 by decide] at b
    have := pos k
    change 0 < -65536*p i + 18874368*p k
    omega

theorem criterion (A B : Nat) (ab : A ≤ B) : Correct A B ↔ Safe A B :=
  ⟨fun h => ⟨Borrow.need ab h, need₂ ab h, need₃ ab h⟩, sufficient ab⟩

theorem minimum {A B : Nat} (ab : A ≤ B) (h : Correct A B) :
    87 ≤ B+27 ∧ (B+27=87 → A=35) := by
  obtain ⟨a,b,_⟩ := (criterion A B ab).mp h
  omega
#print axioms criterion
#print axioms minimum
end Zones
