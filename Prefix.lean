import Foundations
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Option
namespace Deletion
set_option autoImplicit false
open Finset Block

/-- The properties of the initial moduli needed by the prescribed-set grid. -/
structure Prefix (M : ℕ) (P : Finset ℕ) : Prop where
  pos : 0 < M
  good : Good P
  per : ∀ m ∈ P, m ∣ M
  display : ∃ a : ℕ → ℤ, ∀ x : ℤ, Hole P a x ↔ x ≡ 0 [ZMOD (M:ℤ)]
  robust : ∀ T ⊆ P, ∀ a : ℕ → ℤ, (∃ x, Hole T a x) ∧
    ((∀ x y, Hole T a x → Hole T a y → x ≡ y [ZMOD (M:ℤ)]) → T = P)

namespace Prefix

variable {M p A E : ℕ} {P B : Finset ℕ}

theorem start : Prefix 1 ∅ := by
  refine ⟨by decide,by simp [Good],by simp,⟨fun _ => 0,?_⟩,?_⟩
  · intro x
    simp [Hole,Int.ModEq]
  · intro T sub a
    have e := Finset.Subset.antisymm sub (empty_subset _)
    exact ⟨⟨0,by simp [e,Hole]⟩,fun _ => e⟩

/-- A new group of p−1 rows for one digit. -/
structure Step (M p : ℕ) (B : Finset ℕ) : Prop where
  big : 1 < p
  good : Good B
  count : B.card = p-1
  div : ∀ m ∈ B, m ∣ M*p
  sep : ∀ m ∈ B, ∀ x : ℤ, ∀ i j : Fin p,
    shift M x i ≡ shift M x j [ZMOD (m:ℤ)] → i = j

theorem Step.fresh (s : Step M p B) {m : ℕ} (hm : m ∈ B) : ¬ m ∣ M := by
  intro d
  have eq := s.sep m hm 0 ⟨0,Nat.zero_lt_of_lt s.big⟩ ⟨1,s.big⟩
    ((stays d 0 0).trans (stays d 0 1).symm)
  exact Nat.zero_ne_one (congrArg Fin.val eq)

open scoped Classical in
noncomputable def misses (M p : ℕ) (V : Finset ℕ) (r : ℕ → ℤ) (x : ℤ) :=
  Finset.univ.filter (fun i : Fin p => Hole V r (shift M x i))

theorem miss_iff {V : Finset ℕ} {r : ℕ → ℤ} {x : ℤ} {i : Fin p} :
    i ∈ misses M p V r x ↔ Hole V r (shift M x i) := by
  classical
  simp [misses]

theorem Step.missCount (s : Step M p B) {V : Finset ℕ} (sub : V ⊆ B)
    (r : ℕ → ℤ) (x : ℤ) :
    p ≤ (misses M p V r x).card + V.card := by
  classical
  let T := misses M p V r x
  let H := Finset.univ \ T
  have all (i : H) : ∃ n ∈ V, Hits r n (shift M x i.val) := by
    by_contra h
    exact (mem_sdiff.mp i.property).2 (miss_iff.mpr h)
  let f (i : H) : V := ⟨(all i).choose,(all i).choose_spec.1⟩
  have hit (i : H) : Hits r (f i) (shift M x i.val) := (all i).choose_spec.2
  have inj : Function.Injective f := by
    intro i j eq
    have h := hit i
    rw [eq] at h
    exact Subtype.ext (s.sep (f j) (sub (f j).property) x i.val j.val
      (Int.ModEq.trans h (Int.ModEq.symm (hit j))))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have size : H.card = p - T.card := by
    rw [show H = univ \ T from rfl,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin]
  change p ≤ T.card + V.card
  omega

theorem Step.miss (s : Step M p B) {V : Finset ℕ} (sub : V ⊆ B)
    (r : ℕ → ℤ) (x : ℤ) :
    ∃ i : Fin p, Hole V r (shift M x i) := by
  have h := s.missCount sub r x
  have le := card_le_card sub
  rw [s.count] at le
  have := s.big
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (misses M p V r x).card by omega)
  exact ⟨i,miss_iff.mp hi⟩

theorem Step.unique (s : Step M p B) (mp : 0 < M) {V : Finset ℕ} (sub : V ⊆ B)
    (r : ℕ → ℤ) (x : ℤ)
    (one : ∀ i j : Fin p, Hole V r (shift M x i) → Hole V r (shift M x j) →
      shift M x i ≡ shift M x j [ZMOD ((M*p:ℕ):ℤ)]) :
    V = B := by
  classical
  have le : (misses M p V r x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have h := one i j (miss_iff.mp hi) (miss_iff.mp hj)
    have h' : M*i.val ≡ M*j.val [MOD M*p] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' x h)
    have eq := Nat.ModEq.mul_left_cancel' mp.ne' h'
    exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans eq (Nat.mod_eq_of_lt j.isLt)))
  have count := s.missCount sub r x
  apply eq_of_subset_of_card_le sub
  rw [s.count]
  omega

#print axioms Step.unique

theorem robustStep (old : Prefix M P) (s : Step M p B) (T : Finset ℕ) (sub : T ⊆ P ∪ B)
    (a : ℕ → ℤ) :
    (∃ x, Hole T a x) ∧
      ((∀ x y, Hole T a x → Hole T a y → x ≡ y [ZMOD ((M*p:ℕ):ℤ)]) → T = P ∪ B) := by
  let U := T ∩ P
  let V := T ∩ B
  have us : U ⊆ P := inter_subset_right
  have vs : V ⊆ B := inter_subset_right
  obtain ⟨⟨z,hz⟩,force⟩ := old.robust U us a
  have lift (x : ℤ) (hx : Hole U a x) (i : Fin p) (hi : Hole V a (shift M x i)) :
      Hole T a (shift M x i) := by
    rintro ⟨n,hn,hit⟩
    rcases mem_union.mp (sub hn) with hp|hb
    · exact hx ⟨n,mem_inter.mpr ⟨hn,hp⟩,(stays (old.per n hp) x i).symm.trans hit⟩
    · exact hi ⟨n,mem_inter.mpr ⟨hn,hb⟩,hit⟩
  obtain ⟨i,hi⟩ := s.miss vs a z
  refine ⟨⟨_,lift z hz i hi⟩,?_⟩
  intro one
  have vb := s.unique old.pos vs a z
    (fun i j h k => one _ _ (lift z hz i h) (lift z hz j k))
  have up : U = P := by
    apply force
    intro x y hx hy
    obtain ⟨k,hk⟩ := s.miss vs a x
    obtain ⟨l,hl⟩ := s.miss vs a y
    have e := one _ _ (lift x hx k hk) (lift y hy l hl)
    have d := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right M p)) e
    exact (stays (dvd_refl M) x k).symm.trans (d.trans (stays (dvd_refl M) y l))
  apply Subset.antisymm sub
  rw [← up,← vb]
  exact union_subset inter_subset_left inter_subset_left

/-- Assign an arbitrary bijection between the new rows and the nonzero
lifts of 0. This permits any ordering, including the digit tags. -/
theorem displayStep (old : Prefix M P) (s : Step M p B) :
    ∃ r : ℕ → ℤ, ∀ x : ℤ, Hole (P ∪ B) r x ↔ x ≡ 0 [ZMOD ((M*p:ℕ):ℤ)] := by
  classical
  obtain ⟨a,ma⟩ := old.display
  let f : B ≃ ↥(Ico 1 p) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,s.count,Nat.card_Ico])
  let r (n : ℕ) := if h : n ∈ B then shift M 0 (f ⟨n,h⟩) else a n
  have ro (n : ℕ) (hn : n ∈ P) : r n = a n :=
    dif_neg (fun h => s.fresh h (old.per n hn))
  have rn (n : B) : r n = shift M 0 (f n) := by
    unfold r
    rw [dif_pos n.property]
  have pp := Nat.zero_lt_of_lt s.big
  refine ⟨r,?_⟩
  intro x
  constructor
  · intro hx
    have oldHole : Hole P a x := by
      rintro ⟨n,hn,hit⟩
      refine hx ⟨n,mem_union_left _ hn,?_⟩
      rw [Hits,ro n hn]
      exact hit
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp ((ma x).mp oldHole).symm
    rw [sub_zero] at hz
    have pos : 0 < (p:ℤ) := by omega
    have lo := Int.emod_nonneg z pos.ne'
    have hi := Int.emod_lt_of_pos z pos
    let i := (z%(p:ℤ)).toNat
    have zi : z ≡ (i:ℤ) [ZMOD (p:ℤ)] := by
      unfold i Int.ModEq
      rw [Int.toNat_of_nonneg lo,Int.emod_emod]
    have eq : x ≡ shift M 0 i [ZMOD ((M*p:ℕ):ℤ)] := by
      rw [shift,zero_add,hz,Int.natCast_mul,Int.natCast_mul]
      exact zi.mul_left'
    by_cases zero : i=0
    · simpa [shift,zero] using eq
    have ii : i ∈ Ico 1 p := mem_Ico.mpr ⟨by omega,by unfold i;omega⟩
    obtain ⟨n,hn⟩ := f.surjective ⟨i,ii⟩
    refine (hx ⟨n.val,mem_union_right _ n.property,?_⟩).elim
    rw [Hits,rn n,hn]
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (s.div n n.property)) eq
  · intro hx
    rintro ⟨n,hn,hit⟩
    rcases mem_union.mp hn with hp|hb
    · have h := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right M p)) hx
      rw [Hits,ro n hp] at hit
      exact (ma x).mpr h ⟨n,hp,hit⟩
    · let i := f ⟨n,hb⟩
      obtain ⟨il,ih⟩ := mem_Ico.mp i.property
      have h := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (s.div n hb)) hx
      have eq : shift M 0 0 ≡ shift M 0 i [ZMOD (n:ℤ)] := by
        unfold Hits at hit
        rw [show r n = shift M 0 i from rn ⟨n,hb⟩] at hit
        simpa [shift] using h.symm.trans hit
      have zero := congrArg Fin.val (s.sep n hb 0 ⟨0,pp⟩ ⟨i.val,ih⟩ eq)
      change 0 = i.val at zero
      omega

theorem extend (old : Prefix M P) (s : Step M p B) :
    Prefix (M*p) (P ∪ B) ∧ (P ∪ B).card = P.card + (p-1) := by
  have dis : Disjoint P B := disjoint_left.mpr
    (fun m hp hb => s.fresh hb (old.per m hp))
  refine ⟨⟨Nat.mul_pos old.pos (Nat.zero_lt_of_lt s.big),?_,?_,old.displayStep s,
    old.robustStep s⟩,by rw [card_union_of_disjoint dis,s.count]⟩
  · intro m hm
    exact (mem_union.mp hm).elim (old.good m) (s.good m)
  · intro m hm
    exact (mem_union.mp hm).elim (fun h => dvd_mul_of_dvd_left (old.per m h) p) (s.div m)

#print axioms extend

/-- The arithmetic batch from section 2, where A is the p-part of M. -/
def batch (A p : ℕ) := (Ico 1 p).image (fun t => A*p*t)

theorem digit (ap : 0 < A) (pp : 1 < p) (cop : p.Coprime E)
    (all : ∀ t ∈ Ico 1 p, t ∣ E) :
    Step (A*E) p (batch A p) := by
  have pos := Nat.mul_pos ap (Nat.zero_lt_of_lt pp)
  refine ⟨pp,?_,?_,?_,?_⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have le := Nat.le_mul_of_pos_left p ap
    have tle := Nat.le_mul_of_pos_right (A*p) (mem_Ico.mp ht).1
    omega
  · have inj : Function.Injective (fun t => A*p*t) := fun _ _ e => Nat.mul_left_cancel pos e
    rw [batch,card_image_of_injective _ inj,Nat.card_Ico]
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    rw [Nat.mul_right_comm A E p]
    exact Nat.mul_dvd_mul_left _ (all t ht)
  · intro m hm x i j eq
    obtain ⟨t,_,rfl⟩ := mem_image.mp hm
    have h : A*E*i.val ≡ A*E*j.val [MOD A*p*t] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' x eq)
    have h' := Nat.ModEq.of_dvd (dvd_mul_right (A*p) t) h
    rw [Nat.mul_assoc,Nat.mul_assoc] at h'
    have hh := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.mul_left_cancel' ap.ne' h')
    exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans hh (Nat.mod_eq_of_lt j.isLt)))

open Digit

theorem F_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    F (m*n) = F m + F n := by
  change (m*n).factorization.sum (fun p e => e*(p-1)) =
    m.factorization.sum (fun p e => e*(p-1)) + n.factorization.sum (fun p e => e*(p-1))
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem F_prime (hp : p.Prime) : F p = p-1 := by
  change p.factorization.sum (fun q e => e*(q-1)) = p-1
  rw [hp.factorization,Finsupp.sum_single_index (by simp),one_mul]

theorem F_one : F 1 = 0 := by simp [F]

theorem F_pow (mp : 0 < M) (n : ℕ) : F (M^n) = n*F M := by
  induction n with
  | zero => simp [F_one]
  | succ n ih =>
    rw [pow_succ,F_mul (pow_pos mp n) mp,ih,Nat.succ_mul]

/-- Every smaller positive label is available below every prime of M. -/
def Eligible (M : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ M → ∀ t ∈ Ico 1 p, t ∣ M

theorem construct (M : ℕ) (mp : 0 < M) (ok : Eligible M) :
    ∃ P, Prefix M P ∧ P.card = F M := by
  by_cases unit : M = 1
  · subst M
    exact ⟨∅,start,by rw [F_one,card_empty]⟩
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd unit
  let S := M.primeFactors
  have ne : S.Nonempty := ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dq,mp.ne'⟩⟩
  let p := S.max' ne
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp (S.max'_mem ne)
  let N := M/p
  have eq : N*p = M := Nat.div_mul_cancel d
  have np : 0 < N := Nat.div_pos (Nat.le_of_dvd mp d) hp.pos
  have small : N < M := Nat.div_lt_self mp hp.one_lt
  have labels : ∀ t ∈ Ico 1 p, t ∣ N := by
    intro t ht
    obtain ⟨tp,lt⟩ := mem_Ico.mp ht
    have nd : ¬ p ∣ t := fun h => (Nat.not_le_of_lt lt) (Nat.le_of_dvd tp h)
    have cop := (hp.coprime_iff_not_dvd.mpr nd).symm
    exact cop.dvd_of_dvd_mul_right (by rw [eq]; exact ok p hp d t ht)
  have prev : Eligible N := by
    intro r pr dr t ht
    have rm : r ∣ M := by rw [← eq]; exact dvd_mul_of_dvd_left dr p
    have rp : r ≤ p := le_max' S r (Nat.mem_primeFactors.mpr ⟨pr,rm,mp.ne'⟩)
    obtain ⟨tp,tr⟩ := mem_Ico.mp ht
    exact labels t (mem_Ico.mpr ⟨tp,tr.trans_le rp⟩)
  obtain ⟨P,pre,size⟩ := construct N np prev
  let A := p^N.factorization p
  let E := N/A
  have ap : 0 < A := pow_pos hp.pos _
  have split : A*E = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have co : p.Coprime E := Nat.coprime_ordCompl hp np.ne'
  have all : ∀ t ∈ Ico 1 p, t ∣ E := by
    intro t ht
    obtain ⟨tp,lt⟩ := mem_Ico.mp ht
    exact Nat.dvd_ordCompl_of_dvd_not_dvd (labels t ht)
      (fun h => (Nat.not_le_of_lt lt) (Nat.le_of_dvd tp h))
  have step : Step N p (batch A p) := split ▸ digit ap hp.one_lt co all
  obtain ⟨h,c⟩ := pre.extend step
  rw [← eq]
  exact ⟨_,h,by rw [c,size,F_mul np hp.pos,F_prime hp]⟩
termination_by M

#print axioms construct

/-- Every period used in the paper has all the required digit labels. -/
theorem periodEligible {R L n : ℕ} (per : Frame.Period (R-1) L)
    (np : 0 < n) (s : ℕ) : Eligible (L^n * 2^s) := by
  intro p hp dv t ht
  obtain ⟨tp,lt⟩ := mem_Ico.mp ht
  rcases hp.dvd_mul.mp dv with d|d
  · have pd := hp.dvd_of_dvd_pow d
    have le : p ≤ R-1 := by
      simpa using per.bound (j:=0) hp (by simpa using pd)
    exact dvd_mul_of_dvd_left (dvd_trans (per.div t tp (by omega)) (dvd_pow_self L np.ne')) _
  · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
    rw [show t = 1 by omega]
    exact one_dvd _

def threshold (R L u w : ℕ) := (w+u)*F L + (R-1) + w
def period (R L u w k : ℕ) := L^(w+u)*2^(k-threshold R L u w)

/-- The prefix with exactly the slack needed to reach any prescribed k.
The final R−1 line rows and w column rows are counted separately. -/
theorem forPaper {R L u w k : ℕ} (per : Frame.Period (R-1) L)
    (hu : 2 ≤ u) (hk : threshold R L u w ≤ k) :
    ∃ P, Prefix (period R L u w k) P ∧ P.card = F (period R L u w k) ∧
      P.card + (R-1) + w = k := by
  have lp := pow_pos per.pos (w+u)
  have twop := pow_pos (by decide : 0 < (2:ℕ)) (k-threshold R L u w)
  obtain ⟨P,h,c⟩ := construct _ (Nat.mul_pos lp twop) (periodEligible per (by omega) _)
  refine ⟨P,h,c,?_⟩
  rw [c,F_mul lp twop,F_pow per.pos,F_pow (by decide : 0 < (2:ℕ)),F_prime Nat.prime_two]
  unfold threshold at *
  omega

#print axioms forPaper

end Prefix
end Deletion
