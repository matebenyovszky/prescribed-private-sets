import GridModuli
import SmoothPart

namespace Deletion.GridCover
open Finset
set_option autoImplicit false

structure Legal (D : Finset ℕ) (e u : ℕ) (m : ℕ → ℕ) : Prop where
  labels : ∃ A E : ℕ, 0 < A ∧ 0 < E ∧ e = A*E ∧ E.Coprime u ∧
    (∀ p : ℕ, p.Prime → p ∣ A → p ∣ u) ∧ ∃ H : ℕ → ℕ, H 0 = 1 ∧ H (u-1) = E ∧
      (∀ b, b < u → H b ∣ E ∧ m b = A*H b*u)
  inj : Set.InjOn m ↑(range u)
  fresh : ∀ b, b < u → m b ∉ D
  shape : ∀ b, b < u → ∃ d c : ℕ, 0 < d ∧ e = d*c ∧ m b = d*u ∧ c.Coprime u

theorem freshSplit {M R w u ℓ : ℕ} {D : Finset ℕ}
    (mp : 0 < M) (hp : R.Prime) (hl : ℓ.Prime) (hu : 2 ≤ u)
    (wp : 0 < w) (lw : w < ℓ) (lu : u < ℓ) (lr : ℓ < R) (power : ℓ^(w+u) ∣ M)
    (types : ∀ n ∈ D, n ∣ M*R ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ w ∧
      (n = M / ℓ^j * w ∨ n = M / ℓ^j * (R*w))) :
    ∃ m, Legal D (M*R) u m := by
  have up : 0 < u := by omega
  obtain ⟨A,E,ap,ep,ae,co,supp⟩ := smoothPart (Nat.mul_pos mp hp.pos) up
  have nu : ¬ ℓ ∣ u := fun h => lu.not_ge (Nat.le_of_dvd up h)
  have nw : ¬ ℓ ∣ w := fun h => lw.not_ge (Nat.le_of_dvd wp h)
  have nr : ¬ ℓ ∣ R := fun h => lr.ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)
  have na : ¬ ℓ ∣ A := fun d => nu (supp _ hl d)
  have ee : ℓ^u ∣ E := by
    apply ((hl.coprime_iff_not_dvd.mpr na).pow_left u).dvd_of_dvd_mul_left
    rw [← ae]
    exact dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow ℓ (show u ≤ w+u by omega)) power) R
  let H := fun b : ℕ => if b = u-1 then E else ℓ^b
  let m := fun b : ℕ => A * H b * u
  have lt (b : ℕ) (hb : b < u) : ℓ^b < E :=
    (Nat.pow_lt_pow_right hl.one_lt hb).trans_le (Nat.le_of_dvd ep ee)
  have hd (b : ℕ) (hb : b < u) : H b ∣ E := by
    unfold H
    split
    · exact dvd_refl _
    · exact dvd_trans (Nat.pow_dvd_pow ℓ hb.le) ee
  refine ⟨m,⟨A,E,ap,ep,ae,co,supp,H,by simp [H,show 0 ≠ u-1 by omega],
    by simp [H],fun b hb => ⟨hd b hb,rfl⟩⟩,?_,?_,?_⟩
  · intro b hb c hc eq
    have sb := lt b (mem_range.mp hb)
    have sc := lt c (mem_range.mp hc)
    have same : H b = H c := Nat.mul_left_cancel ap (Nat.mul_right_cancel up eq)
    unfold H at same
    split at same <;> split at same
    · omega
    · exact (sc.ne same.symm).elim
    · exact (sb.ne same).elim
    · exact le_antisymm ((Nat.pow_le_pow_iff_right hl.one_lt).mp same.le)
                        ((Nat.pow_le_pow_iff_right hl.one_lt).mp same.ge)
  · intro b hb old
    rcases types _ old with dv | ⟨j,lo,hi,eq⟩
    · rw [ae] at dv
      exact newNotOld ap co hu dv
    have vdata : ∃ v, m b = M / ℓ^j * v ∧ ¬ ℓ ∣ v := by
      rcases eq with h|h
      · exact ⟨w,h,nw⟩
      · exact ⟨R*w,h,fun dv => (hl.dvd_mul.mp dv).elim nr nw⟩
    obtain ⟨v,h,nv⟩ := vdata
    have dj := dvd_trans (Nat.pow_dvd_pow ℓ (show j ≤ w+u by omega)) power
    by_cases last : b = u-1
    · have dp := Nat.div_pos (Nat.le_of_dvd mp dj) (pow_pos hl.pos j)
      have dd : M / ℓ^j * ℓ ∣ M := by
        exact (mul_dvd_mul (dvd_refl (M/ℓ^j)) (dvd_pow_self ℓ (by omega : j ≠ 0))).trans
          (dvd_of_eq (Nat.div_mul_cancel dj))
      apply nv
      apply Nat.dvd_of_mul_dvd_mul_left dp
      rw [← h]
      simp only [m,H,if_pos last,← ae]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dd R) u
    · have du : ℓ^u ∣ M / ℓ^j := by
        apply Nat.dvd_div_of_mul_dvd
        rw [← pow_add]
        exact dvd_trans (Nat.pow_dvd_pow ℓ (by omega)) power
      have d : ℓ^(b+1) ∣ m b := by
        rw [h]
        exact dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow ℓ hb) du) v
      simp only [m,H,if_neg last,pow_succ] at d
      rw [Nat.mul_comm A, Nat.mul_assoc] at d
      exact (hl.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos b) d)).elim na nu
  · intro b hb
    have hp' := Nat.pos_of_dvd_of_pos (hd b hb) ep
    obtain ⟨c,ec⟩ := hd b hb
    exact ⟨A*H b,c,Nat.mul_pos ap hp',by rw [ae,ec,Nat.mul_assoc],rfl,
      Nat.Coprime.of_dvd_left (show c ∣ E by rw [ec]; exact dvd_mul_left _ _) co⟩

#print axioms freshSplit
end Deletion.GridCover
