import Labels
namespace Residues
set_option autoImplicit false
open Finset
variable {e u w : ℕ} {m : ℕ → ℕ} {old : ℤ → Prop} {Y : Finset ℕ}

/-- The row labelled b is the class eb modulo m b. The other old rows
    are represented by their union old. -/
def Hit (e : ℕ) (m : ℕ → ℕ) (b : ℕ) (x : ℤ) :=
  x ≡ (e:ℤ)*b [ZMOD (m b:ℤ)]

def Essential (old : ℤ → Prop) (e u : ℕ) (m : ℕ → ℕ) (b : ℕ) :=
  ∃ x : ℤ, ¬ old x ∧ ∀ c : ℕ, c < u → c ≠ b → ¬ Hit e m c x

structure Split (old : ℤ → Prop) (e u w : ℕ) (m : ℕ → ℕ) (Y : Finset ℕ) : Prop where
  up : 0 < u
  outside : ∀ x : ℤ, ¬ old x → ∃ t : ℤ, x = (e:ℤ)*t
  privateSet : ∀ t : ℤ, ¬ old ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)]
  shape : ∀ b : ℕ, b < u → ∃ d c : ℕ, 0 < d ∧ e = d*c ∧ m b = d*u ∧ c.Coprime u

theorem cancel {c u : ℕ} {x y : ℤ} (h : c.Coprime u)
    (eq : (c:ℤ)*x ≡ (c:ℤ)*y [ZMOD (u:ℤ)]) : x ≡ y [ZMOD (u:ℤ)] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp eq
  have one := Nat.gcd_eq_gcd_ab c u
  rw [h.gcd_eq_one,Int.natCast_one] at one
  apply Int.modEq_iff_dvd.mpr
  refine ⟨z * c.gcdA u + (y-x)*c.gcdB u,?_⟩
  calc
    y-x = ((c:ℤ)*c.gcdA u + (u:ℤ)*c.gcdB u)*(y-x) := by rw [← one,one_mul]
    _ = ((c:ℤ)*y - (c:ℤ)*x)*c.gcdA u + (u:ℤ)*((y-x)*c.gcdB u) := by ring
    _ = _ := by rw [hz];ring

theorem Split.onRow (h : Split old e u w m Y) {b : ℕ} (hb : b < u) (t : ℤ) :
    Hit e m b ((e:ℤ)*t) ↔ t ≡ (b:ℤ) [ZMOD (u:ℤ)] := by
  obtain ⟨d,c,dp,ed,md,co⟩ := h.shape b hb
  rw [Hit,ed,md,Int.natCast_mul,Int.natCast_mul,mul_assoc,mul_assoc]
  constructor
  · intro eq
    exact cancel co (Int.ModEq.mul_left_cancel' (Int.natCast_pos.mpr dp).ne' eq)
  · intro eq
    exact (eq.mul_left (c:ℤ)).mul_left'

theorem Split.existsLabel (h : Split old e u w m Y) (t : ℤ) :
    ∃ b : ℕ, b < u ∧ t ≡ (b:ℤ) [ZMOD (u:ℤ)] := by
  have up : 0 < (u:ℤ) := Int.natCast_pos.mpr h.up
  have lo := Int.emod_nonneg t up.ne'
  have hi := Int.emod_lt_of_pos t up
  refine ⟨(t%(u:ℤ)).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg lo]
  exact (Int.emod_emod _ _).symm

theorem Split.covers (h : Split old e u w m Y) (x : ℤ) :
    old x ∨ ∃ b : ℕ, b < u ∧ Hit e m b x := by
  by_cases hx : old x
  · exact Or.inl hx
  obtain ⟨t,rfl⟩ := h.outside x hx
  obtain ⟨b,hb,eq⟩ := h.existsLabel t
  exact Or.inr ⟨b,hb,(h.onRow hb t).mpr eq⟩

theorem Split.criterion (h : Split old e u w m Y) {b : ℕ} (hb : b < u) :
    Essential old e u m b ↔ ∃ y ∈ Y, y ≡ b [MOD w.gcd u] := by
  constructor
  · rintro ⟨x,hx,miss⟩
    obtain ⟨t,rfl⟩ := h.outside x hx
    obtain ⟨y,hy,eq⟩ := (h.privateSet t).mp hx
    obtain ⟨c,hc,ct⟩ := h.existsLabel t
    have same : c = b := by
      by_contra ne
      exact miss c hc ne ((h.onRow hc t).mpr ct)
    subst c
    obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp eq.symm
    refine ⟨y,hy,Int.natCast_modEq_iff.mp ((orbit w u y b).mp ⟨s,?_⟩)⟩
    rw [show (y:ℤ)+(w:ℤ)*s = t by omega]
    exact ct
  · rintro ⟨y,hy,eq⟩
    obtain ⟨s,hs⟩ := (orbit w u y b).mpr (Int.natCast_modEq_iff.mpr eq)
    let t := (y:ℤ)+(w:ℤ)*s
    have ty : t ≡ (y:ℤ) [ZMOD (w:ℤ)] := by
      apply Int.ModEq.symm
      unfold t
      rw [Int.modEq_iff_dvd,add_sub_cancel_left]
      exact dvd_mul_right _ _
    refine ⟨(e:ℤ)*t,(h.privateSet t).mpr ⟨y,hy,ty⟩,?_⟩
    intro c hc ne hit
    have cb : c ≡ b [MOD u] := Int.natCast_modEq_iff.mp (((h.onRow hc t).mp hit).symm.trans hs)
    exact ne ((Nat.mod_eq_of_lt hc).symm.trans (Eq.trans cb (Nat.mod_eq_of_lt hb)))

open scoped Classical in
noncomputable def essentialRows (old : ℤ → Prop) (e u : ℕ) (m : ℕ → ℕ) :=
  (range u).filter (Essential old e u m)

theorem Split.count (h : Split old e u w m Y) :
    (essentialRows old e u m).card = u / u.gcd w * (classes (u.gcd w) Y).card := by
  classical
  have gp := Nat.gcd_pos_of_pos_right w h.up
  have roweq : essentialRows old e u m = labels u (w.gcd u) Y := by
    ext b
    rw [essentialRows,mem_filter,mem_range,mem_labels Y gp (Nat.gcd_dvd_right _ _)]
    exact and_congr_right (fun hb => h.criterion hb)
  rw [roweq,labelCount Y gp (Nat.gcd_dvd_right _ _),Nat.gcd_comm w u]

#print axioms Split.covers
#print axioms Split.criterion
#print axioms Split.count
end Residues
