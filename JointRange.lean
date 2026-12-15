import Essential
namespace Residues
set_option autoImplicit false
open Finset

/-- All feasible numbers of occupied classes modulo g at prescribed size.
    The capacity inequality is the division-free form of the ceiling bound. -/
theorem rangeClasses {w g : ℕ} (gp : 0 < g) (dv : g ∣ w) (z t : ℕ) :
    (∃ Y ⊆ range w, Y.card = z ∧ (classes g Y).card = t) ↔
      t ≤ g ∧ t ≤ z ∧ z ≤ w/g * t := by
  constructor
  · rintro ⟨Y,sub,rfl,rfl⟩
    have cs : classes g Y ⊆ range g := by
      intro r hr
      obtain ⟨y,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ gp)
    have ys : Y ⊆ labels w g Y := by
      intro y hy
      exact (mem_labels Y gp dv).mpr ⟨mem_range.mp (sub hy),y,hy,Nat.ModEq.refl _⟩
    exact ⟨by simpa using card_le_card cs,card_image_le,
      by rw [← labelCount Y gp dv];exact card_le_card ys⟩
  · rintro ⟨tg,tz,cap⟩
    have tw : t ≤ w := by
      by_cases wp : w = 0
      · simp [wp] at cap
        omega
      exact tg.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero wp) dv)
    have inc : range t ⊆ labels w g (range t) := by
      intro y hy
      exact (mem_labels _ gp dv).mpr ⟨(mem_range.mp hy).trans_le tw,y,hy,Nat.ModEq.refl _⟩
    have self : classes g (range t) = range t := by
      ext r
      constructor
      · intro hr
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
        rwa [Nat.mod_eq_of_lt ((mem_range.mp hy).trans_le tg)]
      · intro hr
        exact mem_image.mpr ⟨r,hr,Nat.mod_eq_of_lt ((mem_range.mp hr).trans_le tg)⟩
    have big : z ≤ (labels w g (range t)).card := by
      rw [labelCount _ gp dv,self,card_range]
      exact cap
    obtain ⟨Y,lo,hi,size⟩ := exists_subsuperset_card_eq inc (by rwa [card_range]) big
    have cs : classes g Y = range t := by
      ext r
      constructor
      · intro hr
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
        obtain ⟨_,a,ha,ay⟩ := (mem_labels _ gp dv).mp (hi hy)
        rw [← (show a%g = y%g from ay),Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le tg)]
        exact ha
      · intro hr
        exact mem_image.mpr ⟨r,lo hr,Nat.mod_eq_of_lt ((mem_range.mp hr).trans_le tg)⟩
    exact ⟨Y,fun _ hy => mem_range.mpr ((mem_labels _ gp dv).mp (hi hy)).1,
      size,by rw [cs,card_range]⟩

/-- Exact range for any fixed family that realizes all sets at size z.
    The hypothesis is the separate construction problem. -/
theorem jointRange {w u z : ℕ} (up : 0 < u) (e : ℕ) (m : ℕ → ℕ)
    (realize : ∀ Y ⊆ range w, Y.card = z → ∃ old : ℤ → Prop, Split old e u w m Y)
    (J : ℕ) :
    (∃ Y ⊆ range w, Y.card = z ∧ ∃ old, Split old e u w m Y ∧
      (essentialRows old e u m).card = J) ↔
    ∃ t, t ≤ u.gcd w ∧ t ≤ z ∧ z ≤ w/(u.gcd w) * t ∧ J = u/(u.gcd w) * t := by
  have eq := rangeClasses (Nat.gcd_pos_of_pos_left w up) (Nat.gcd_dvd_right u w) z
  constructor
  · rintro ⟨Y,sub,sz,old,h,rfl⟩
    obtain ⟨l,r,c⟩ := (eq (classes (u.gcd w) Y).card).mp ⟨Y,sub,sz,rfl⟩
    exact ⟨_,l,r,c,h.count⟩
  · rintro ⟨t,l,r,c,rfl⟩
    obtain ⟨Y,sub,sz,ct⟩ := (eq t).mpr ⟨l,r,c⟩
    obtain ⟨old,h⟩ := realize Y sub sz
    exact ⟨Y,sub,sz,old,h,by rw [h.count,ct]⟩

#print axioms rangeClasses
#print axioms jointRange
end Residues
