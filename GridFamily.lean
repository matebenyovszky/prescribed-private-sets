import GridModuli
import GridRealize
import PermLabels
import Mathlib.Data.Nat.Prime.Infinite

namespace Deletion.GridCover
set_option autoImplicit false
open Finset

variable {R L u w ℓ k z : ℕ}

theorem parameters (u w : ℕ) :
    ∃ ℓ R L : ℕ, Frame.Period (R-1) L ∧ R.Prime ∧ ℓ.Prime ∧
      w < ℓ ∧ u < ℓ ∧ ℓ < R ∧ 2 < ℓ := by
  obtain ⟨ℓ,lo,hl⟩ := Nat.exists_infinite_primes (max (max u w) 2 + 1)
  obtain ⟨R,hi,hp⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let A := Ico 1 R
  refine ⟨ℓ,R,A.lcm id,⟨?_,?_,?_⟩,hp,hl,by omega,by omega,by omega,by omega⟩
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

/-- This set has no dependence on Y other than its prescribed cardinality z. -/
def fixed (M R w ℓ z : ℕ) (P : Finset ℕ) :=
  P ∪ lines R (lineMod M R) ∪
    ((Icc 1 z).image (fun i => M/ℓ^i * (R*w)) ∪
     (Icc (z+1) w).image (fun i => M/ℓ^i * w))

theorem fixedFamily (per : Frame.Period (R-1) L) (hp : R.Prime) (hl : ℓ.Prime)
    (hu : 2 ≤ u) (wp : 0 < w) (lw : w < ℓ) (lu : u < ℓ) (lr : ℓ < R)
    (hk : Prefix.threshold R L u w ≤ k) (zp : 1 ≤ z) (zw : z ≤ w) :
    let M := Prefix.period R L u w k
    ∃ D : Finset ℕ, D.card = k ∧ IRR D ∧ D.lcm id = M*R*w ∧ M*R ∈ D ∧
      (∀ n ∈ D, n ∣ M*R ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ w ∧
        (n = M / ℓ^j * w ∨ n = M / ℓ^j * (R*w))) ∧
      (∀ Y ⊆ range w, Y.card = z → ∃ a : ℕ → ℤ, Covers D a ∧ a (M*R) = 0 ∧
        ∀ t : ℤ, Hole (D.erase (M*R)) a (((M*R:ℕ):ℤ)*t) ↔
          ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)]) := by
  intro M
  obtain ⟨P,pref,_,size⟩ := Prefix.forPaper per hu hk
  let D := fixed M R w ℓ z P
  have real (Y : Finset ℕ) (ys : Y ⊆ range w) (sz : Y.card = z) :
      D.card = k ∧ IRR D ∧ D.lcm id = M*R*w ∧ M*R ∈ D ∧
      ∃ a : ℕ → ℤ, Covers D a ∧ a (M*R) = 0 ∧
        ∀ t : ℤ, Hole (D.erase (M*R)) a (((M*R:ℕ):ℤ)*t) ↔
          ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)] := by
    obtain ⟨f,inj,lo,hi,fb⟩ := chooseLabels ys sz
    have yn : Y.Nonempty := card_pos.mp (by omega)
    obtain ⟨s,g⟩ := paperData pref per hp hl hu lw lu lr rfl ys yn inj fb
    have eq : family R w P (lineMod M R) (colMod M R w ℓ Y f) = D := by
      unfold family cols colMod
      exact congrArg (fun C => P ∪ lines R (lineMod M R) ∪ C)
        (columnImage ys lo hi (fun j => M / ℓ^j) R)
    obtain ⟨irr,showing⟩ := s.realize pref.per pref.robust pref.display g
    rw [← eq]
    exact ⟨s.size.trans size,irr,s.lcm_eq pref.per,
      mem_union_left _ (mem_union_right _ s.shape.top),showing⟩
  obtain ⟨card,irr,lc,top,_⟩ := real (range z) (range_mono zw) (card_range _)
  refine ⟨D,card,irr,lc,top,?_,fun Y ys sz => (real Y ys sz).2.2.2.2⟩
  intro n hn
  rcases mem_union.mp hn with old|col
  · left
    rcases mem_union.mp old with row|line
    · exact dvd_mul_of_dvd_left (pref.per _ row) _
    obtain ⟨i,hi,rfl⟩ := mem_image.mp line
    have s := paperSuitable per hp hl hu wp lw lu lr (show M = _ from rfl)
    have h := dvd_period (lineMod M R i) M
    rw [s.lper _ hi] at h
    exact h
  · right
    rcases mem_union.mp col with rest|full
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp rest
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      exact ⟨j,lo,hi.trans zw,Or.inr rfl⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp full
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      exact ⟨j,by omega,hi,Or.inl rfl⟩

theorem paperWeight (per : Frame.Period (R-1) L) (hp : R.Prime) (wp : 0 < w)
    (hk : Prefix.threshold R L u w ≤ k) :
    Digit.F (Prefix.period R L u w k * R * w) + w = k + Digit.F w := by
  let s := k - Prefix.threshold R L u w
  have lp := pow_pos per.pos (w+u)
  have tp := pow_pos (by decide : 0 < (2:ℕ)) s
  have mp : 0 < Prefix.period R L u w k := Nat.mul_pos lp tp
  rw [Prefix.F_mul (Nat.mul_pos mp hp.pos) wp,Prefix.F_mul mp hp.pos,
      Prefix.F_prime hp,Prefix.period,Prefix.F_mul lp tp,Prefix.F_pow per.pos,
      Prefix.F_pow (by decide : 0 < (2:ℕ)),Prefix.F_prime Nat.prime_two]
  have rp := hp.pos
  dsimp [s, Prefix.threshold] at hk ⊢
  omega

#print axioms paperWeight
#print axioms parameters
#print axioms fixedFamily
end Deletion.GridCover
