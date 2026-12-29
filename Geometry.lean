import Bounds
/- AI-written, no human review. Elementary bounds on sorted slots. -/
namespace Zones

theorem Term.limit {x : Term} (hx : x.prod ∨ x.acc) : mag x.q < p 25 := by
  rcases hx with h|h
  · exact h.2.1
  · exact Int.lt_of_lt_of_le h.2.1 (mono (by decide : 24 ≤ 25))

theorem Term.nonzero {x : Term} (hx : x.prod ∨ x.acc) (h : 0 < x.n) :
    p 0 ≤ mag x.q := by
  have e : p 0 = 1 := rfl
  rcases hx with t|t
  · exact Int.le_trans (mono (by decide : 0 ≤ 16)) (t.2.2.1 h)
  · have := t.2.2.2.2
    unfold mag
    omega

theorem Term.normal {x : Term} (hx : x.prod ∨ x.acc) (h : 0 < x.n) (a : x.n ≠ 126) :
    p 16 ≤ mag x.q := by
  rcases hx with t|t
  · exact t.2.2.1 h
  · have nz := t.2.2.2.2
    have b := t.2.2.1 (by omega)
    exact Int.le_trans (mono (by decide : 16 ≤ 23)) (t.2.2.2.1 (by omega))

theorem Term.huge {x : Term} (hx : x.prod ∨ x.acc) (h : 381 ≤ x.n) :
    p 23 ≤ mag x.q := by
  rcases hx with t|t
  · exact t.2.2.2 h
  · have := t.1
    omega

theorem members {x y z : Term} (h : Triple x y z) :
    (x.prod ∨ x.acc) ∧ (y.prod ∨ y.acc) ∧ (z.prod ∨ z.acc) := by
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [a,b,c]

theorem grid (a : Int) {k n : Nat} (h : k ≤ n) : p k ∣ a * p n :=
  by
    obtain ⟨r,hr⟩ := dvdP h
    exact ⟨r*a, by rw [hr, Int.mul_comm a, Int.mul_assoc]⟩

theorem twice (i : Nat) : p (i+1) = p i + p i := by
  rw [step, show p 1 = 2 from rfl]
  omega

theorem room {k n : Nat} (h : k+25 ≤ n) : p (k+24) + p k ≤ p n := by
  have a := mono h
  rw [show k+25 = k+24+1 by omega, twice] at a
  have := mono (show k ≤ k+24 by omega)
  omega

theorem shortTail {q r : Int} (hq : mag q < p 25) (hr : mag r < p 25)
    {i j k : Nat} (h : i+26 ≤ k) (g : j ≤ i) :
    mag (q*p i + r*p j) < p k := by
  have l := small (n:=i) hq
  have s := small (n:=j) hr
  have a := mono (show j+25 ≤ i+25 by omega)
  have b := mono h
  rw [show i+26 = i+25+1 by omega, twice] at b
  unfold mag at *
  omega

end Zones
