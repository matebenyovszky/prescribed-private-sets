import GridDisplay
namespace Deletion.GridCover
set_option autoImplicit false
open Finset

variable {M R w : ℕ} {P Y : Finset ℕ} {l d : ℕ → ℕ}

theorem Available.zero (s : Available M R w P Y l d) : 0 ∈ (range R).erase 1 :=
  mem_erase.mpr ⟨by decide,mem_range.mpr (Nat.zero_lt_of_lt s.rp)⟩

theorem Available.shape (s : Available M R w P Y l d) :
    Shape M R w (lines R l) (cols w d) := by
  refine ⟨s.mp,s.wp,s.co,?_,?_,?_,?_,?_,mem_image.mpr ⟨0,s.zero,s.dist⟩⟩
  · rw [lines,card_image_of_injOn s.li,
        card_erase_of_mem (mem_range.mpr s.rp),card_range]
    have := s.rp
    omega
  · rw [cols,card_image_of_injOn s.ci,card_range]
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [s.lp i hi]
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [s.cp i hi]
    split
    · exact dvd_mul_left _ _
    · exact dvd_refl _
  · obtain ⟨y,hy⟩ := s.yn
    refine ⟨d y,mem_image.mpr ⟨y,s.ys hy,rfl⟩,?_⟩
    rw [s.cp y (s.ys hy),if_pos hy]
    exact dvd_mul_right _ _

theorem Available.size (s : Available M R w P Y l d) :
    (family R w P l d).card = P.card + (R-1) + w := by
  rw [family,card_union_of_disjoint s.disC,card_union_of_disjoint s.disL,
    s.shape.cols]
  have := s.shape.lines
  omega

/-- Exact test on the zero fibre. -/
theorem scale (mp : 0 < M) (m : ℕ) (x y : ℤ) :
    (M:ℤ)*x ≡ (M:ℤ)*y [ZMOD (m:ℤ)] ↔ x ≡ y [ZMOD (period M m:ℤ)] := by
  let g := m.gcd M
  have gp : 0 < g := Nat.gcd_pos_of_pos_right m mp
  have co : (M/g).Coprime (m/g) := (Nat.coprime_div_gcd_div_gcd gp).symm
  have mm : ((g:ℤ) * (↑(M/g):ℤ)) = (M:ℤ) := by
    rw [← Int.natCast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right m M)]
  have dm : ((g:ℤ) * (↑(m/g):ℤ)) = (m:ℤ) := by
    rw [← Int.natCast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left m M)]
  change _ ↔ x ≡ y [ZMOD (↑(m/g):ℤ)]
  constructor
  · intro h
    rw [← mm,← dm,mul_assoc,mul_assoc] at h
    exact Residues.cancel co (Int.ModEq.mul_left_cancel' (Int.natCast_pos.mpr gp).ne' h)
  · intro h
    rw [← mm,← dm,mul_assoc,mul_assoc]
    exact (h.mul_left (↑(M/g):ℤ)).mul_left'

theorem representative {q : ℕ} (qp : 0 < q) (x : ℤ) :
    ∃ i ∈ range q, x ≡ (i:ℤ) [ZMOD (q:ℤ)] := by
  let i := Five.modFin x q qp
  exact ⟨i.val,mem_range.mpr i.isLt,by
    unfold i
    rw [Five.modVal]
    exact (Int.emod_emod _ _).symm⟩

theorem Available.target (s : Available M R w P Y l d) (x : ℤ) :
    ∃ y ∈ range w, x ≡ (R:ℤ) * y [ZMOD (w:ℤ)] := by
  obtain ⟨z,hz⟩ := (Residues.orbit R w 0 x).mpr
    (by rw [s.co.gcd_eq_one,Int.natCast_one];exact Int.modEq_one)
  rw [zero_add] at hz
  obtain ⟨y,hy,eq⟩ := representative s.wp z
  exact ⟨y,hy,hz.symm.trans (eq.mul_left _)⟩

/-- All columns can use the same CRT choice of first coordinate. A
    modulus of relative period w simply ignores the first coordinate. -/
def start (co : R.Coprime w) (y : ℕ) : ℕ :=
  (Nat.chineseRemainder co 1 (R*y)).val

structure Display (M R w : ℕ) (P : Finset ℕ) (l d : ℕ → ℕ)
    (co : R.Coprime w) (a : ℕ → ℤ) : Prop where
  base : ∀ x : ℤ, Hole P a x ↔ x ≡ 0 [ZMOD (M:ℤ)]
  line : ∀ i ∈ (range R).erase 1, a (l i) = (M:ℤ)*i
  col : ∀ y ∈ range w, a (d y) = (M:ℤ) * start co y

theorem Available.assign (s : Available M R w P Y l d)
    (pref : ∃ a : ℕ → ℤ, ∀ x : ℤ, Hole P a x ↔ x ≡ 0 [ZMOD (M:ℤ)]) :
    ∃ a : ℕ → ℤ, Display M R w P l d s.co a := by
  classical
  obtain ⟨r,hr⟩ := pref
  let a (m : ℕ) : ℤ := if m ∈ P then r m
    else if m ∈ lines R l then (M:ℤ) * Function.invFunOn l (↑((range R).erase 1)) m
    else (M:ℤ) * start s.co (Function.invFunOn d (↑(range w)) m)
  refine ⟨a,?_,?_,?_⟩
  · intro x
    rw [← hr]
    unfold Hole
    apply not_congr
    apply exists_congr
    intro m
    apply and_congr_right
    intro hm
    simp only [Hits,a,if_pos hm]
  · intro i hi
    have mem : l i ∈ lines R l := mem_image.mpr ⟨i,hi,rfl⟩
    have out : l i ∉ P := fun pp => disjoint_left.mp s.disL pp mem
    unfold a
    rw [if_neg out,if_pos mem,s.li.leftInvOn_invFunOn hi]
  · intro y hy
    have mem : d y ∈ cols w d := mem_image.mpr ⟨y,hy,rfl⟩
    have out : d y ∉ P := fun pp => disjoint_left.mp s.disC (mem_union_left _ pp) mem
    have off : d y ∉ lines R l := fun ll => disjoint_left.mp s.disC (mem_union_right _ ll) mem
    unfold a
    rw [if_neg out,if_neg off,s.ci.leftInvOn_invFunOn hy]

variable {a : ℕ → ℤ}

theorem Available.lineHit (s : Available M R w P Y l d) (h : Display M R w P l d s.co a)
    {i : ℕ} (hi : i ∈ (range R).erase 1) (x : ℤ) :
    Hits a (l i) ((M:ℤ)*x) ↔ x ≡ (i:ℤ) [ZMOD (R:ℤ)] := by
  rw [Hits,h.line i hi,scale s.mp,s.lp i hi]

theorem Available.colHit (s : Available M R w P Y l d) (h : Display M R w P l d s.co a)
    {y : ℕ} (hy : y ∈ range w) (x : ℤ) :
    Hits a (d y) ((M:ℤ)*x) ↔
      x ≡ (R:ℤ)*y [ZMOD (w:ℤ)] ∧ (y ∈ Y → x ≡ 1 [ZMOD (R:ℤ)]) := by
  have one : (start s.co y:ℤ) ≡ 1 [ZMOD (R:ℤ)] := by
    exact Int.natCast_modEq_iff.mpr (Nat.chineseRemainder s.co 1 (R*y)).property.1
  have ry : (start s.co y:ℤ) ≡ (R:ℤ)*y [ZMOD (w:ℤ)] := by
    rw [← Int.natCast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.chineseRemainder s.co 1 (R*y)).property.2
  rw [Hits,h.col y hy,scale s.mp,s.cp y hy]
  by_cases yY : y ∈ Y
  · have co : (R:ℤ).natAbs.Coprime (w:ℤ).natAbs := by simpa using s.co
    rw [if_pos yY,Int.natCast_mul,← Int.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨fun ⟨l₁,l₂⟩ => ⟨l₂.trans ry,fun _ => l₁.trans one⟩,
      fun ⟨r₁,r₂⟩ => ⟨(r₂ yY).trans one.symm,r₁.trans ry.symm⟩⟩
  · rw [if_neg yY]
    exact ⟨fun e => ⟨e.trans ry,fun f => (yY f).elim⟩,fun h => h.1.trans ry.symm⟩

theorem Available.displayCover (s : Available M R w P Y l d) (h : Display M R w P l d s.co a) :
    Covers (family R w P l d) a := by
  intro x
  by_cases hole : Hole P a x
  · have z := (h.base x).mp hole
    obtain ⟨t,xt⟩ := Int.modEq_iff_dvd.mp z.symm
    rw [sub_zero] at xt
    rw [xt]
    by_cases one : t ≡ 1 [ZMOD (R:ℤ)]
    · obtain ⟨y,hy,hy'⟩ := s.target t
      exact ⟨d y,mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩),
        (s.colHit h hy t).mpr ⟨hy',fun _ => one⟩⟩
    · obtain ⟨i,hi,eq⟩ := representative (Nat.zero_lt_of_lt s.rp) t
      have ne : i ≠ 1 := fun e => one (by rw [e,Int.natCast_one] at eq; exact eq)
      have mem : i ∈ (range R).erase 1 := mem_erase.mpr ⟨ne,hi⟩
      exact ⟨l i,mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem,rfl⟩)),
        (s.lineHit h mem t).mpr eq⟩
  · obtain ⟨m,hm,hit⟩ := not_not.mp hole
    exact ⟨m,mem_union_left _ (mem_union_left _ hm),hit⟩

theorem Available.privateSet (s : Available M R w P Y l d) (h : Display M R w P l d s.co a)
    (t : ℤ) :
    Hole ((family R w P l d).erase (M*R)) a (((M*R:ℕ):ℤ)*t) ↔
      ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)] := by
  rw [Int.natCast_mul,mul_assoc]
  have z : (R:ℤ)*t ≡ 0 [ZMOD (R:ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_zero]
    exact dvd_mul_right _ _
  constructor
  · intro hole
    obtain ⟨y,hy,ty⟩ := s.target ((R:ℤ) * t)
    refine ⟨y,?_,Residues.cancel s.co ty⟩
    by_contra off
    have mem : d y ∈ cols w d := mem_image.mpr ⟨y,hy,rfl⟩
    have ne : d y ≠ M*R := fun e => disjoint_left.mp s.disC
      (mem_union_right _ s.shape.top) (e ▸ mem)
    exact hole ⟨d y,mem_erase.mpr ⟨ne,mem_union_right _ mem⟩,
      (s.colHit h hy _).mpr ⟨ty,fun f => (off f).elim⟩⟩
  · rintro ⟨y,hy,ty⟩ ⟨m,hm,hit⟩
    obtain ⟨ne,mem⟩ := mem_erase.mp hm
    rcases mem_union.mp mem with old|cc
    · rcases mem_union.mp old with pp|ll
      · have ho : Hole P a ((M:ℤ)*((R:ℤ)*t)) := by
          apply (h.base _).mpr
          apply Int.ModEq.symm
          rw [Int.modEq_iff_dvd,sub_zero]
          exact dvd_mul_right _ _
        exact ho ⟨_,pp,hit⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ll
      have eq : i ≡ 0 [MOD R] := Int.natCast_modEq_iff.mp
        (((s.lineHit h hi _).mp hit).symm.trans z)
      have lt := mem_range.mp (mem_erase.mp hi).2
      have iz : i = 0 := by
        unfold Nat.ModEq at eq
        rwa [Nat.mod_eq_of_lt lt,Nat.zero_mod] at eq
      exact ne (iz ▸ s.dist)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp cc
      obtain ⟨tj,one⟩ := (s.colHit h hj _).mp hit
      have eq : y ≡ j [MOD w] := Int.natCast_modEq_iff.mp
        (ty.symm.trans (Residues.cancel s.co tj))
      have yj : y = j := by
        unfold Nat.ModEq at eq
        rwa [Nat.mod_eq_of_lt (mem_range.mp (s.ys hy)),Nat.mod_eq_of_lt (mem_range.mp hj)] at eq
      have bad : 0 ≡ 1 [MOD R] := Int.natCast_modEq_iff.mp (z.symm.trans (one (yj ▸ hy)))
      unfold Nat.ModEq at bad
      rw [Nat.zero_mod,Nat.mod_eq_of_lt s.rp] at bad
      exact Nat.zero_ne_one bad

/-- A row of relative period q divides M*q, with no restriction on
    common prime factors of the row and the prefix period. -/
theorem dvd_period (m M : ℕ) : m ∣ M * period M m := by
  have g : m.gcd M ∣ M := Nat.gcd_dvd_right _ _
  have a := mul_dvd_mul g (dvd_refl (period M m))
  unfold period at a
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m M)] at a
  exact a

theorem Available.divides (s : Available M R w P Y l d) (per : ∀ m ∈ P, m ∣ M)
    (m : ℕ) (hm : m ∈ family R w P l d) : m ∣ M*R*w := by
  rcases mem_union.mp hm with old|cc
  · rcases mem_union.mp old with pp|ll
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (per _ pp) R) w
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ll
      have := dvd_period (l i) M
      rw [s.lp i hi] at this
      exact dvd_mul_of_dvd_left this _
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp cc
    have := dvd_period (d y) M
    rw [s.cp y hy] at this
    rw [Nat.mul_assoc]
    refine dvd_trans this (mul_dvd_mul (dvd_refl _) ?_)
    split
    · exact dvd_refl _
    · exact dvd_mul_left _ _

theorem Available.lcm_eq (s : Available M R w P Y l d) (per : ∀ m ∈ P, m ∣ M) :
    (family R w P l d).lcm id = M*R*w := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd (s.divides per)
  let N := (family R w P l d).lcm id
  have top : M*R ∣ N := dvd_lcm (mem_union_left _ (mem_union_right _ s.shape.top))
  obtain ⟨t,nt⟩ := dvd_trans (dvd_mul_right M R) top
  obtain ⟨y,hy⟩ := s.yn
  have rest : d y ∣ N := dvd_lcm (mem_union_right _ (mem_image.mpr ⟨y,s.ys hy,rfl⟩))
  rw [nt] at rest
  have ht : period M (d y) ∣ t := by
    have h : Hits (fun _ => 0) (d y) (Block.shift M 0 t) := by
      unfold Hits Block.shift
      rw [zero_add]
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd, sub_zero]
      exact Int.natCast_dvd_natCast.mpr rest
    have h0 : Hits (fun _ => 0) (d y) (Block.shift M 0 0) := by
      simp [Hits,Block.shift,Int.ModEq]
    have eq := fibre_hits s.mp h0 h
    apply Int.natCast_dvd_natCast.mp
    have := Nat.modEq_iff_dvd.mp eq
    simpa using this
  rw [s.cp y (s.ys hy),if_pos hy] at ht
  change M*R*w ∣ N
  rw [nt,Nat.mul_assoc]
  exact mul_dvd_mul (dvd_refl _) ht

theorem Available.realize (s : Available M R w P Y l d)
    (per : ∀ m ∈ P, m ∣ M) (rob : Robust M P)
    (pref : ∃ a : ℕ → ℤ, ∀ x : ℤ, Hole P a x ↔ x ≡ 0 [ZMOD (M:ℤ)])
    (good : Good (family R w P l d)) :
    IRR (family R w P l d) ∧ ∃ a : ℕ → ℤ, Covers (family R w P l d) a ∧
      a (M*R) = 0 ∧ ∀ t : ℤ, Hole ((family R w P l d).erase (M*R)) a (((M*R:ℕ):ℤ)*t) ↔
        ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)] := by
  obtain ⟨a,h⟩ := s.assign pref
  have cov := s.displayCover h
  refine ⟨s.shape.irr per rob good ⟨a,cov⟩,a,cov,?_,s.privateSet h⟩
  rw [← s.dist,h.line 0 s.zero,Int.natCast_zero,mul_zero]

#print axioms Available.shape
#print axioms Available.size
#print axioms Available.lcm_eq
#print axioms Available.realize
end Deletion.GridCover
