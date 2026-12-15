import Essential
namespace Residues
set_option autoImplicit false
open Finset
variable {e u w b y : ℕ} {m : ℕ → ℕ} {old : ℤ → Prop} {Y : Finset ℕ}

/-- The lifts of a prescribed point y that reach label b. -/
def cell (u w b y : ℕ) :=
  (range (u*w)).filter (fun t => t % u = b ∧ t % w = y)

theorem cellCount (bu : b < u) (yw : y < w) (eq : y % u.gcd w = b % u.gcd w) :
    (cell u w b y).card = u.gcd w := by
  have up : 0 < u := lt_of_le_of_lt (Nat.zero_le _) bu
  have wp : 0 < w := lt_of_le_of_lt (Nat.zero_le _) yw
  let L := u.lcm w
  have lp : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero up.ne' wp.ne')
  have mul : u.gcd w * L = u*w := Nat.gcd_mul_lcm u w
  have dv : L ∣ u*w := ⟨u.gcd w,by rw [Nat.mul_comm L,mul]⟩
  have congr : b ≡ y [MOD u.gcd w] := eq.symm
  let r := (Nat.chineseRemainder' congr).val
  have ru : r ≡ b [MOD u] := (Nat.chineseRemainder' congr).property.1
  have rw' : r ≡ y [MOD w] := (Nat.chineseRemainder' congr).property.2
  have lt : r < L := Nat.chineseRemainder'_lt_lcm congr up.ne' wp.ne'
  have same : cell u w b y = lifts (u*w) L r := by
    ext t
    rw [cell,mem_filter,mem_range,mem_lifts lp dv lt]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨ht,hw⟩
      have tu : t ≡ b [MOD u] := ht.trans (Nat.mod_eq_of_lt bu).symm
      have tw : t ≡ y [MOD w] := hw.trans (Nat.mod_eq_of_lt yw).symm
      have tr : t ≡ r [MOD L] := Nat.mod_lcm (tu.trans ru.symm) (tw.trans rw'.symm)
      exact Eq.trans tr (Nat.mod_eq_of_lt lt)
    · intro h
      have tr : t ≡ r [MOD L] := h.trans (Nat.mod_eq_of_lt lt).symm
      exact ⟨Eq.trans ((Nat.ModEq.of_dvd (Nat.dvd_lcm_left u w) tr).trans ru)
        (Nat.mod_eq_of_lt bu),Eq.trans ((Nat.ModEq.of_dvd (Nat.dvd_lcm_right u w) tr).trans rw')
        (Nat.mod_eq_of_lt yw)⟩
  have inj : Function.Injective (fun t => r+t*L) :=
    fun _ _ h => Nat.mul_right_cancel lp (Nat.add_left_cancel h)
  rw [same,lifts,card_image_of_injective _ inj,card_range]
  exact Nat.mul_right_cancel lp ((Nat.div_mul_cancel dv).trans mul.symm)

def fibre (u w b : ℕ) (Y : Finset ℕ) :=
  Y.filter fun y => y % u.gcd w = b % u.gcd w

def indices (u w b : ℕ) (Y : Finset ℕ) :=
  (fibre u w b Y).biUnion (cell u w b)

theorem mem_indices {t : ℕ} :
    t ∈ indices u w b Y ↔ t < u*w ∧ t % u = b ∧ t % w ∈ Y := by
  constructor
  · intro h
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp h
    obtain ⟨lt,bu,rfl⟩ := mem_filter.mp ht
    exact ⟨mem_range.mp lt,bu,(mem_filter.mp hy).1⟩
  · rintro ⟨lt,bu,hy⟩
    refine mem_biUnion.mpr ⟨t%w,mem_filter.mpr ⟨hy,?_⟩,
      mem_filter.mpr ⟨mem_range.mpr lt,bu,rfl⟩⟩
    rw [← bu,Nat.mod_mod_of_dvd t (Nat.gcd_dvd_right u w),
      Nat.mod_mod_of_dvd t (Nat.gcd_dvd_left u w)]

theorem indexCount (bu : b < u) (ys : Y ⊆ range w) :
    (indices u w b Y).card = u.gcd w * (fibre u w b Y).card := by
  have dis : Set.PairwiseDisjoint (↑(fibre u w b Y) : Set ℕ) (cell u w b) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro t hi hj
    exact ne ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)
  rw [indices,card_biUnion dis]
  calc
    _ = ∑ _y ∈ fibre u w b Y, u.gcd w := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hy,eq⟩ := mem_filter.mp hi
      exact cellCount bu (mem_range.mp (ys hy)) eq
    _ = _ := by simp [Nat.mul_comm]

open scoped Classical in
/-- Private points of the displayed row labelled b, in the full common
    multiple e*u*w. Each integer representative is counted once. -/
noncomputable def privateLifts (old : ℤ → Prop) (e u w : ℕ) (m : ℕ → ℕ) (b : ℕ) :=
  (range (e*(u*w))).filter fun (x : ℕ) =>
    ¬ old x ∧ Hit e m b x ∧ ∀ c : ℕ, c < u → c ≠ b → ¬ Hit e m c x

theorem Split.liftCount (h : Split old e u w m Y) (ep : 0 < e)
    (ys : Y ⊆ range w) (bu : b < u) :
    (privateLifts old e u w m b).card = u.gcd w * (fibre u w b Y).card := by
  classical
  have eq : privateLifts old e u w m b = (indices u w b Y).image (fun t => e*t) := by
    ext x
    rw [privateLifts,mem_filter,mem_range]
    constructor
    · rintro ⟨lt,miss,hit,_⟩
      have dv : e ∣ x := Int.natCast_dvd_natCast.mp (h.outside _ miss)
      obtain ⟨t,rfl⟩ := dv
      rw [Int.natCast_mul] at miss hit
      obtain ⟨y,hy,ty⟩ := (h.privateSet _).mp miss
      have tw : t % w = y := Eq.trans (Int.natCast_modEq_iff.mp ty)
        (Nat.mod_eq_of_lt (mem_range.mp (ys hy)))
      have tu : t % u = b := Eq.trans (Int.natCast_modEq_iff.mp ((h.onRow bu _).mp hit))
        (Nat.mod_eq_of_lt bu)
      exact mem_image.mpr ⟨t,mem_indices.mpr ⟨Nat.lt_of_mul_lt_mul_left lt,tu,by rw [tw];exact hy⟩,rfl⟩
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨lt,tu,tw⟩ := mem_indices.mp ht
      rw [Int.natCast_mul]
      have tb : (t:ℤ) ≡ (b:ℤ) [ZMOD (u:ℤ)] :=
        Int.natCast_modEq_iff.mpr (tu.trans (Nat.mod_eq_of_lt bu).symm)
      refine ⟨Nat.mul_lt_mul_of_pos_left lt ep,(h.privateSet _).mpr
        ⟨t%w,tw,Int.natCast_modEq_iff.mpr (Nat.mod_modEq t w).symm⟩,(h.onRow bu _).mpr tb,?_⟩
      intro c cu ne hc
      have cb : c ≡ b [MOD u] :=
        Int.natCast_modEq_iff.mp (((h.onRow cu _).mp hc).symm.trans tb)
      exact ne ((Nat.mod_eq_of_lt cu).symm.trans (Eq.trans cb (Nat.mod_eq_of_lt bu)))
  have inj : Function.Injective (fun t => e*t) := fun _ _ ht => Nat.mul_left_cancel ep ht
  rw [eq,card_image_of_injective _ inj,indexCount bu ys]

#print axioms cellCount
#print axioms indexCount
#print axioms Split.liftCount
end Residues
