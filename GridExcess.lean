import GridFamily
import Mathlib.Tactic.Linarith

namespace Deletion.GridCover
set_option autoImplicit false
open Finset

/-- The two consecutive primes specified in the explicit threshold exist. -/
theorem firstParameters (u w : ℕ) :
    ∃ ℓ R L : ℕ, Frame.Period (R-1) L ∧ R.Prime ∧ ℓ.Prime ∧
      w < ℓ ∧ u < ℓ ∧ ℓ < R ∧ 2 < ℓ ∧
      (∀ p : ℕ, p.Prime → max (max u w) 2 < p → ℓ ≤ p) ∧
      (∀ p : ℕ, p.Prime → ℓ < p → R ≤ p) := by
  let a := max (max u w) 2
  have left := Nat.exists_infinite_primes (a+1)
  let ℓ := Nat.find left
  obtain ⟨hl,pl⟩ := Nat.find_spec left
  have right := Nat.exists_infinite_primes (ℓ+1)
  let R := Nat.find right
  obtain ⟨hr,pr⟩ := Nat.find_spec right
  have r : ℓ < R := hr
  have l : max (max u w) 2 < ℓ := hl
  let A := Ico 1 R
  refine ⟨ℓ,R,A.lcm id,⟨?_,?_,?_⟩,pr,pl,by omega,by omega,r,by omega,
    fun p hp h => Nat.find_min' left ⟨h,hp⟩,fun p hp h => Nat.find_min' right ⟨h,hp⟩⟩
  · apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro m hm
    exact (show 0 < m from (mem_Ico.mp hm).1).ne'
  · intro m mp mr
    exact dvd_lcm (f:=id) (show m ∈ A from mem_Ico.mpr ⟨mp,by omega⟩)
  · intro n h
    apply Finset.lcm_dvd
    intro m hm
    obtain ⟨mp,mr⟩ := mem_Ico.mp hm
    exact h m mp (by omega)

/-- For composite w even the inequality F w + 1 ≤ w is strict. -/
theorem weightBound (w : ℕ) (wp : 0 < w) :
    Digit.F w < w ∧ (2 ≤ w → ¬ w.Prime → Digit.F w + 1 < w) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h : 2 ≤ w
    · by_cases pr : w.Prime
      · rw [Prefix.F_prime pr]
        exact ⟨by omega,fun _ no => (no pr).elim⟩
      obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq h).mp pr
      have ap : 2 ≤ a := by
        by_contra no
        have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
        rw [one_mul,e] at this
        omega
      have bp : 2 ≤ b := by
        by_contra no
        have := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
        rw [mul_one,e] at this
        omega
      have apos : 0 < a := by omega
      have bpos : 0 < b := by omega
      have low := (ih a ha apos).1
      have high := (ih b hb bpos).1
      have gap : Digit.F w + 1 < w := by
        rw [← e,Prefix.F_mul apos bpos]
        nlinarith
      exact ⟨by omega,fun _ _ => gap⟩
    · have eq : w = 1 := by omega
      rw [eq,Prefix.F_one]
      omega

/-- Every single-row deletion of a minimal cover preserves its period.
    A private point repeats modulo the lcm of all the surviving rows. -/
theorem erasePeriod {D : Finset ℕ} (mi : MIN D) {n : ℕ} (hn : n ∈ D) :
    (D.erase n).lcm id = D.lcm id := by
  obtain ⟨a,cov,priv⟩ := mi
  obtain ⟨x,hx,only⟩ := priv n hn
  let d := (D.erase n).lcm id
  obtain ⟨m,hm,hit⟩ := cov (x+(d:ℤ))
  have eq : m = n := by
    by_contra ne
    have div : m ∣ d := dvd_lcm (mem_erase.mpr ⟨ne,hm⟩)
    have h : x ≡ x+(d:ℤ) [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd,add_sub_cancel_left]
      exact Int.natCast_dvd_natCast.mpr div
    exact ne (only m hm (h.trans hit))
  subst m
  have h := Int.modEq_iff_dvd.mp (Int.ModEq.trans hx (Int.ModEq.symm hit))
  rw [add_sub_cancel_left] at h
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    exact dvd_lcm (mem_erase.mp hj).2
  · apply Finset.lcm_dvd
    intro j hj
    by_cases e : j = n
    · subst j
      exact Int.natCast_dvd_natCast.mp h
    exact dvd_lcm (mem_erase.mpr ⟨e,hj⟩)

/-- The composite-width construction fails the proper-subset digit criterion
    at every single-row deletion, even though its input is irreducible. -/
theorem compositeExcess {D : Finset ℕ} {w : ℕ} (mi : MIN D)
    (weight : Digit.F (D.lcm id) + w = D.card + Digit.F w)
    (hw : 2 ≤ w) (np : ¬ w.Prime) (n : ℕ) (hn : n ∈ D) :
    Digit.F ((D.erase n).lcm id) < (D.erase n).card := by
  have h := (weightBound w (by omega)).2 hw np
  rw [erasePeriod mi hn,card_erase_of_mem hn]
  omega

#print axioms firstParameters
#print axioms weightBound
#print axioms erasePeriod
#print axioms compositeExcess
end Deletion.GridCover
