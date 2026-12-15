import GridDisplay
import Prefix

namespace Deletion.GridCover
set_option autoImplicit false
open Finset

def lineMod (M R i : ℕ) := if i=0 then M*R else R*i
def colMod (M R w ℓ : ℕ) (Y : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :=
  (M / ℓ^(f y)) * (if y ∈ Y then R*w else w)

variable {M R w u ℓ L k : ℕ} {P Y : Finset ℕ} {f : ℕ → ℕ}

theorem scaledPeriod {A b c : ℕ} (a : 0 < A) (co : b.Coprime c) :
    period (A*c) (A*b) = b := by
  rw [period,Nat.gcd_mul_left,co.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ a]

theorem quotientPeriod {n b : ℕ} (mp : 0 < M) (d : n ∣ M) (co : b.Coprime n) :
    period M (M/n*b) = b := by
  have np := Nat.pos_of_dvd_of_pos d mp
  have ap := Nat.div_pos (Nat.le_of_dvd mp d) np
  have h := scaledPeriod ap co
  rwa [Nat.div_mul_cancel d] at h

theorem divisorPeriod {n : ℕ} (mp : 0 < M) (d : n ∣ M) : period M n = 1 := by
  obtain ⟨c,rfl⟩ := d
  have pos := Nat.pos_of_dvd_of_pos (dvd_mul_right n c) mp
  simpa only [mul_one] using scaledPeriod pos (Nat.coprime_one_left c)

structure Suitable (M R w ℓ : ℕ) : Prop where
  mp : 0 < M
  rp : R.Prime
  lp : ℓ.Prime
  wp : 0 < w
  lw : w < ℓ
  lr : ℓ < R
  rm : R.Coprime M
  div : ∀ i, 0 < i → i < R → i ∣ M
  labels : ∀ j ≤ w, ℓ^j ∣ M ∧ R ≤ M / ℓ^j

theorem paperSuitable (per : Frame.Period (R-1) L) (hp : R.Prime) (hl : ℓ.Prime)
    (hu : 2 ≤ u) (wp : 0 < w) (lw : w < ℓ) (lu : u < ℓ) (lr : ℓ < R)
    (eq : M = Prefix.period R L u w k) : Suitable M R w ℓ := by
  have mp : 0 < M := by
    rw [eq,Prefix.period]
    exact Nat.mul_pos (pow_pos per.pos _) (pow_pos (by decide) _)
  have lm : L^(w+u) ∣ M := by rw [eq,Prefix.period];exact dvd_mul_right _ _
  have rm : R.Coprime M := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    rw [eq,Prefix.period] at d
    rcases hp.dvd_mul.mp d with h|h
    · have r : R ≤ R-1 := by simpa using per.bound (j:=0) hp (by simpa using hp.dvd_of_dvd_pow h)
      omega
    · have r := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      omega
  refine ⟨mp,hp,hl,wp,lw,lr,rm,?_,?_⟩
  · intro i ip ir
    exact dvd_trans (per.div i ip (by omega))
      (dvd_trans (dvd_pow_self L (show w+u ≠ 0 by omega)) lm)
  · intro j jw
    have d : ℓ^j * L^2 ∣ M := by
      have l := per.div ℓ hl.pos (by omega)
      have ld : ℓ^j ∣ L^j := pow_dvd_pow_of_dvd l j
      have s : L^j * L^2 ∣ L^(w+u) := by
        rw [← pow_add];exact Nat.pow_dvd_pow L (by omega)
      exact dvd_trans (mul_dvd_mul ld (dvd_refl _)) (dvd_trans s lm)
    have lmj : ℓ^j ∣ M := dvd_trans (dvd_mul_right _ _) d
    have qp := Nat.div_pos (Nat.le_of_dvd mp lmj) (pow_pos hl.pos _)
    have le := Nat.le_of_dvd per.pos (per.div (R-1) (by omega) le_rfl)
    have s := Nat.mul_le_mul_right L (show 2 ≤ L by omega)
    rw [← sq] at s
    exact ⟨lmj,le_trans (by omega) (Nat.le_of_dvd qp (Nat.dvd_div_of_mul_dvd d))⟩

namespace Suitable

theorem co (s : Suitable M R w ℓ) : R.Coprime w := by
  apply s.rp.coprime_iff_not_dvd.mpr
  intro d
  exact (not_le_of_gt (s.lw.trans s.lr)) (Nat.le_of_dvd s.wp d)

theorem large (s : Suitable M R w ℓ) : R ≤ M := by simpa using (s.labels 0 (Nat.zero_le _)).2

theorem lper (s : Suitable M R w ℓ) (i : ℕ) (hi : i ∈ (range R).erase 1) :
    period M (lineMod M R i) = R := by
  have ir := mem_range.mp (mem_erase.mp hi).2
  unfold lineMod
  split
  · simpa only [mul_one] using scaledPeriod s.mp (Nat.coprime_one_right R)
  next ne =>
    have ip := Nat.pos_of_ne_zero ne
    obtain ⟨c,hc⟩ := s.div i ip ir
    have cr : R.Coprime c := Nat.Coprime.of_dvd_right
      (show c ∣ M from hc.symm ▸ dvd_mul_left c i) s.rm
    rw [hc,Nat.mul_comm R i]
    exact scaledPeriod ip cr

theorem cper (s : Suitable M R w ℓ) (Y : Finset ℕ) (fb : ∀ y ∈ range w, 1 ≤ f y ∧ f y ≤ w)
    (y : ℕ) (hy : y ∈ range w) :
    period M (colMod M R w ℓ Y f y) = if y ∈ Y then R*w else w := by
  apply quotientPeriod s.mp (s.labels _ (fb y hy).2).1
  have a : ℓ.Coprime R := (s.rp.coprime_iff_not_dvd.mpr
    (fun d => (not_le_of_gt s.lr) (Nat.le_of_dvd s.lp.pos d))).symm
  have b : ℓ.Coprime w := s.lp.coprime_iff_not_dvd.mpr
    (fun d => (not_le_of_gt s.lw) (Nat.le_of_dvd s.wp d))
  apply Nat.Coprime.pow_right
  split
  · exact (a.mul_right b).symm
  · exact b.symm

theorem lineInjective (s : Suitable M R w ℓ) :
    Set.InjOn (lineMod M R) ↑((range R).erase 1) := by
  intro i hi j hj eq
  have ir := mem_range.mp (mem_erase.mp hi).2
  have jr := mem_range.mp (mem_erase.mp hj).2
  have h := s.large
  have cancel : ∀ a b, R*a = R*b → a=b := fun _ _ => Nat.mul_left_cancel s.rp.pos
  unfold lineMod at eq
  rw [Nat.mul_comm M R] at eq
  split_ifs at eq
  · omega
  · have := cancel _ _ eq;omega
  · have := cancel _ _ eq;omega
  · exact cancel _ _ eq

theorem colInjective (s : Suitable M R w ℓ) (Y : Finset ℕ)
    (inj : Set.InjOn f ↑(range w)) (fb : ∀ y ∈ range w, 1 ≤ f y ∧ f y ≤ w) :
    Set.InjOn (colMod M R w ℓ Y f) ↑(range w) := by
  intro i hi j hj eq
  have tag := (s.cper Y fb i hi).symm.trans
    ((congrArg (period M) eq).trans (s.cper Y fb j hj))
  have pos : 0 < (if j ∈ Y then R*w else w) := by
    split
    · exact Nat.mul_pos s.rp.pos s.wp
    · exact s.wp
  unfold colMod at eq
  rw [tag] at eq
  have div := Nat.mul_right_cancel pos eq
  have d1 := Nat.div_mul_cancel (s.labels _ (fb i hi).2).1
  have d2 := Nat.div_mul_cancel (s.labels _ (fb j hj).2).1
  rw [div] at d1
  have qp := lt_of_lt_of_le s.rp.pos (s.labels _ (fb j hj).2).2
  exact inj hi hj ((Nat.pow_right_inj s.lp.one_lt).mp (Nat.mul_left_cancel qp (d1.trans d2.symm)))

theorem colLarge (s : Suitable M R w ℓ) (ys : Y ⊆ range w) (yn : Y.Nonempty)
    {y : ℕ} (hy : y ∈ range w) : 1 < (if y ∈ Y then R*w else w) := by
  split
  · exact lt_of_lt_of_le s.rp.one_lt (Nat.le_mul_of_pos_right _ s.wp)
  next ny =>
    obtain ⟨i,hi⟩ := yn
    have a := mem_range.mp (ys hi)
    have b := mem_range.mp hy
    have ne : i ≠ y := fun e => ny (e ▸ hi)
    omega

theorem distinct (s : Suitable M R w ℓ) (Y : Finset ℕ)
    (fb : ∀ y ∈ range w, 1 ≤ f y ∧ f y ≤ w)
    (i : ℕ) (hi : i ∈ (range R).erase 1) (y : ℕ) (hy : y ∈ range w) :
    lineMod M R i ≠ colMod M R w ℓ Y f y := by
  intro eq
  by_cases mem : y ∈ Y
  · have ir := mem_range.mp (mem_erase.mp hi).2
    obtain ⟨fl,fu⟩ := fb y hy
    obtain ⟨dv,le⟩ := s.labels _ fu
    let D := M/ℓ^(f y)
    have dp : 0 < D := lt_of_lt_of_le s.rp.pos le
    have big : R ≤ D*w := le_trans le (Nat.le_mul_of_pos_right D s.wp)
    have small : D*w < M := by
      have lh : ℓ ≤ ℓ^(f y) := by simpa using Nat.pow_le_pow_right s.lp.pos fl
      have sl := Nat.mul_lt_mul_of_pos_left (s.lw.trans_le lh) dp
      rwa [show D*ℓ^(f y) = M from Nat.div_mul_cancel dv] at sl
    rw [colMod,if_pos mem,Nat.mul_left_comm,lineMod,Nat.mul_comm M R] at eq
    split at eq <;> have := Nat.mul_left_cancel s.rp.pos eq <;> unfold D at * <;> omega
  · have cp := s.cper Y fb y hy
    rw [if_neg mem,← eq,s.lper i hi] at cp
    exact (s.lw.trans s.lr).ne cp.symm

theorem data (s : Suitable M R w ℓ) (h : Prefix M P) (ys : Y ⊆ range w) (yn : Y.Nonempty)
    (inj : Set.InjOn f ↑(range w)) (fb : ∀ y ∈ range w, 1 ≤ f y ∧ f y ≤ w) :
    Available M R w P Y (lineMod M R) (colMod M R w ℓ Y f) ∧
      Good (family R w P (lineMod M R) (colMod M R w ℓ Y f)) := by
  have largeL : ∀ n ∈ lines R (lineMod M R), 1 < period M n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [s.lper _ hi]
    exact s.rp.one_lt
  have largeC : ∀ n ∈ cols w (colMod M R w ℓ Y f), 1 < period M n := by
    intro n hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    rw [s.cper Y fb y hy]
    exact s.colLarge ys yn hy
  have pp : ∀ n ∈ P, period M n = 1 := fun n hn => divisorPeriod s.mp (h.per n hn)
  refine ⟨⟨s.mp,s.rp.one_lt,s.wp,s.co,ys,yn,s.lineInjective,s.colInjective Y inj fb,
      by simp [lineMod],s.lper,s.cper Y fb,?_,?_⟩,?_⟩
  · exact disjoint_left.mpr (fun n pn ln => (largeL n ln).ne (pp n pn).symm)
  · apply disjoint_left.mpr
    intro n hn cn
    rcases mem_union.mp hn with pn|ln
    · exact (largeC n cn).ne (pp n pn).symm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ln
    obtain ⟨y,hy,e⟩ := mem_image.mp cn
    exact s.distinct Y fb i hi y hy e.symm
  · intro n hn
    have le : period M n ≤ n := Nat.div_le_self _ _
    rcases mem_union.mp hn with l|cn
    · rcases mem_union.mp l with pn|ln
      · exact h.good n pn
      exact (largeL n ln).trans_le le
    exact (largeC n cn).trans_le le

end Suitable

theorem paperData (h : Prefix M P) (per : Frame.Period (R-1) L)
    (hp : R.Prime) (hl : ℓ.Prime) (hu : 2 ≤ u) (lw : w < ℓ) (lu : u < ℓ) (lr : ℓ < R)
    (eq : M = Prefix.period R L u w k) (ys : Y ⊆ range w) (yn : Y.Nonempty)
    (inj : Set.InjOn f ↑(range w)) (fb : ∀ y ∈ range w, 1 ≤ f y ∧ f y ≤ w) :
    Available M R w P Y (lineMod M R) (colMod M R w ℓ Y f) ∧
      Good (family R w P (lineMod M R) (colMod M R w ℓ Y f)) := by
  obtain ⟨i,hi⟩ := yn
  have wp := Nat.zero_lt_of_lt (mem_range.mp (ys hi))
  exact (paperSuitable per hp hl hu wp lw lu lr eq).data h ys ⟨i,hi⟩ inj fb

#print axioms paperData

end Deletion.GridCover
