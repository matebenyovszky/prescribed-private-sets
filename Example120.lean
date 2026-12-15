import Essential
namespace Residues.Example120
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- All rows in section 4 except 0 mod 30. -/
def old (second : Bool) (x : ℤ) : Prop :=
  x%2 = 1 ∨ x%3 = 1 ∨ x%6 = 2 ∨ x%5 = 2 ∨ x%10 = 8 ∨ x%15 = 9 ∨ x%40 = 16 ∨
    x%120 = (if second then 36 else 6) ∨ x%8 = (if second then 6 else 4) ∨ x%24 = 18

instance (s : Bool) (x : ℤ) : Decidable (old s x) := by unfold old;infer_instance

def Y (s : Bool) : Finset ℕ := if s then {0,2} else {0,1}
def modulus (flip : Bool) (b : ℕ) := if b = (if flip then 1 else 0) then 4 else 60

lemma periodic (s : Bool) (x : ℤ) : old s (x%120) ↔ old s x := by
  unfold old
  rw [Int.emod_emod_of_dvd x (by decide : (2:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (3:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (6:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (5:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (10:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (15:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (40:ℤ) ∣ 120),Int.emod_emod,
      Int.emod_emod_of_dvd x (by decide : (8:ℤ) ∣ 120),
      Int.emod_emod_of_dvd x (by decide : (24:ℤ) ∣ 120)]

lemma outside (s : Bool) (x : ℤ) (h : ¬ old s x) : ∃ t : ℤ, x = (30:ℤ)*t := by
  have check : ∀ b : Bool, ∀ i : Fin 120, old b i.val ∨ (i.val:ℤ)%30 = 0 := by decide +kernel
  have lo := Int.emod_nonneg x (by decide : (120:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<120)
  have a := check s ⟨(x%120).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg lo,periodic,Int.emod_emod_of_dvd x (by decide : (30:ℤ) ∣ 120)] at a
  exact Int.dvd_of_emod_eq_zero (a.resolve_left h)

lemma privateSet (s : Bool) (t : ℤ) :
    ¬ old s (30*t) ↔ ∃ y ∈ Y s, t ≡ (y:ℤ) [ZMOD 4] := by
  have check : ∀ b : Bool, ∀ i : Fin 4,
      ¬ old b (30*i.val) ↔ ∃ y ∈ Y b, (i.val:ℤ) ≡ (y:ℤ) [ZMOD 4] := by
    unfold Int.ModEq
    decide +kernel
  have lo := Int.emod_nonneg t (by decide : (4:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos t (by decide : (0:ℤ)<4)
  have a := check s ⟨(t%4).toNat,by omega⟩
  have mod : (30*(t%4))%120 = (30*t)%120 := by omega
  simp only [Int.toNat_of_nonneg lo,Int.ModEq,Int.emod_emod] at a
  rw [← periodic s (30*(t%4)),mod,periodic] at a
  exact a

theorem exampleSplit (s flip : Bool) : Split (old s) 30 2 4 (modulus flip) (Y s) := by
  refine ⟨by decide,outside s,privateSet s,?_⟩
  intro b _
  unfold modulus
  by_cases eq : b = (if flip then 1 else 0)
  · rw [if_pos eq]
    exact ⟨2,15,by decide,by decide,by decide,by decide⟩
  · rw [if_neg eq]
    exact ⟨30,1,by decide,by decide,by decide,by decide⟩

theorem endpoints (s flip : Bool) :
    (Y s).card = 2 ∧
    (essentialRows (old s) 30 2 (modulus flip)).card = if s then 1 else 2 := by
  rw [(exampleSplit s flip).count]
  cases s <;> decide +kernel

#print axioms exampleSplit
#print axioms endpoints
end Residues.Example120
