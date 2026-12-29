import Geometry
/- AI-written, no human review. Tail direction. -/
namespace Zones

theorem common {a b : Int} {i j d : Nat} :
    Side (a*p i + b*p j) (a*p (i+d) + b*p (j+d)) := by
  rw [step i d, step j d, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul]
  have hd := pos d
  generalize a*p i + b*p j = t
  have z : (0:Int)*p d = 0 := Int.zero_mul _
  by_cases h : t < 0
  · have := Int.mul_lt_mul_of_pos_right h hd
    unfold Side
    omega
  by_cases g : t = 0
  · rw [g,z]; exact ⟨Iff.rfl,Iff.rfl⟩
  have := Int.mul_lt_mul_of_pos_right (show 0 < t by omega) hd
  unfold Side
  omega

theorem unchanged {x y : Int} (h : mag y < mag x) : Side (x+y) x := by
  unfold Side
  unfold mag at h
  omega

theorem dominant {a b : Int} {k : Nat} (ha : p k ≤ mag a) (hb : mag b < p 25)
    {i j r s : Nat} (h : j+25 ≤ i+k) (g : s+25 ≤ r+k) :
    Side (a*p i + b*p j) (a*p r + b*p s) := by
  have x := large (n:=i) ha
  have y := large (n:=r) ha
  have m := small (n:=j) hb
  have n := small (n:=s) hb
  have l := mono h
  have t := mono g
  have v := common (a:=a) (b:=0) (i:=i) (j:=j) (d:=r)
  have w := common (a:=a) (b:=0) (i:=r) (j:=s) (d:=i)
  simp only [Int.zero_mul, Int.add_zero, Nat.add_comm r i] at v w
  have h₁ := unchanged (Int.lt_of_lt_of_le m (Int.le_trans l x))
  have h₂ := unchanged (Int.lt_of_lt_of_le n (Int.le_trans t y))
  exact ⟨h₁.1.trans (v.1.trans (w.1.symm.trans h₂.1.symm)),
         h₁.2.trans (v.2.trans (w.2.symm.trans h₂.2.symm))⟩

end Zones
