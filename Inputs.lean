import Bounds

/- AI-written, no human review. Finite magnitude domain after decoding.
   i = max(exponentField,1)-1. Nonzero q may have either sign. -/
namespace Zones

def Factor (i a : Nat) : Prop := i ≤ 253 ∧ a < 256 ∧ (0 < i → 128 ≤ a)

def Product (x : Term) : Prop :=
  ∃ i j a b : Nat, Factor i a ∧ Factor j b ∧ x.n = i+j ∧
    mag x.q = ↑(512*(a*b)) ∧ (x.q = 0 → x.n = 0)

def Addend (x : Term) : Prop :=
  (x.q = 0 ∧ x.n = 0) ∨
  (x.q ≠ 0 ∧ 126 ≤ x.n ∧ x.n ≤ 379 ∧ mag x.q < 16777216 ∧
    (127 ≤ x.n → 8388608 ≤ mag x.q))

def Inputs (x y z : Term) : Prop :=
  (Addend x ∧ Product y ∧ Product z) ∨ (Product x ∧ Addend y ∧ Product z) ∨
  (Product x ∧ Product y ∧ Addend z)

theorem Product.sound {x : Term} (h : Product x) : x.prod := by
  obtain ⟨i,j,a,b,⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,e,f,g⟩ := h
  have m := Nat.mul_le_mul (show a ≤ 255 by omega) (show b ≤ 255 by omega)
  unfold Term.prod
  rw [show p 25 = 33554432 by decide, show p 16 = 65536 by decide,
      show p 23 = 8388608 by decide]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro u
    have a1 : 1 ≤ a := by
      by_cases ha : a=0
      · rw [ha, Nat.zero_mul] at f; unfold mag at f; omega
      · omega
    have b1 : 1 ≤ b := by
      by_cases hb : b=0
      · rw [hb, Nat.mul_zero] at f; unfold mag at f; omega
      · omega
    by_cases hi : 0 < i
    · have := Nat.mul_le_mul (h₃ hi) b1; omega
    · have := Nat.mul_le_mul a1 (h₆ (by omega)); omega
  · intro u
    have := Nat.mul_le_mul (h₃ (by omega)) (h₆ (by omega))
    omega

theorem Addend.sound {x : Term} (h : Addend x) : x.acc := by
  unfold Term.acc
  rw [show p 24 = 16777216 by decide, show p 23 = 8388608 by decide]
  rcases h with ⟨a,b⟩|⟨a,b,c,d,e⟩
  · rw [a,b]; decide
  · exact ⟨c,d,fun _ => b,e,fun q => False.elim (a q)⟩

theorem Inputs.sound {x y z : Term} (h : Inputs x y z) : Triple x y z := by
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact .inl ⟨a.sound,b.sound,c.sound⟩
  · exact .inr (.inl ⟨a.sound,b.sound,c.sound⟩)
  · exact .inr (.inr ⟨a.sound,b.sound,c.sound⟩)

end Zones
