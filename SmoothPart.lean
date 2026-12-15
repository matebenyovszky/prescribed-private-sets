import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace Deletion.GridCover
set_option autoImplicit false

/-- Move repeated common factors into the part supported on the primes
    of u. The remaining factor is coprime to u. -/
theorem smoothPart {e u : ℕ} (ep : 0 < e) (up : 0 < u) :
    ∃ A E : ℕ, 0 < A ∧ 0 < E ∧ e = A*E ∧ E.Coprime u ∧
      (∀ p : ℕ, p.Prime → p ∣ A → p ∣ u) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases c : e.Coprime u
    · exact ⟨1,e,by decide,ep,(one_mul e).symm,c,fun _ hp dv => (hp.not_dvd_one dv).elim⟩
    let g := e.gcd u
    have gp : 0 < g := Nat.gcd_pos_of_pos_right e up
    have ne : g ≠ 1 := fun h => c h
    obtain ⟨q,eq⟩ := Nat.gcd_dvd_left e u
    have gq : e = g*q := eq
    have qp : 0 < q := Nat.pos_of_ne_zero (fun hz => ep.ne' (by rw [gq,hz,mul_zero]))
    have qlt : q < e := by
      have h := Nat.mul_lt_mul_of_pos_right (show 1 < g by omega) qp
      rw [one_mul,← gq] at h
      exact h
    obtain ⟨A,E,ap,bp,ae,co,all⟩ := ih q qlt qp
    refine ⟨g*A,E,Nat.mul_pos gp ap,bp,by rw [gq,ae,Nat.mul_assoc],co,?_⟩
    intro p hp dv
    rcases hp.dvd_mul.mp dv with d|d
    · exact dvd_trans d (Nat.gcd_dvd_right e u)
    · exact all p hp d

/-- A new split row cannot divide the modulus that was split. -/
theorem newNotOld {A E u h : ℕ} (ap : 0 < A) (co : E.Coprime u) (big : 2 ≤ u) :
    ¬ A*h*u ∣ A*E := by
  intro dv
  rw [Nat.mul_assoc] at dv
  have d : u ∣ E := dvd_trans (dvd_mul_left u h) (Nat.dvd_of_mul_dvd_mul_left ap dv)
  have one := (Nat.coprime_self u).mp (Nat.Coprime.of_dvd_left d co)
  omega

#print axioms smoothPart
#print axioms newNotOld
end Deletion.GridCover
