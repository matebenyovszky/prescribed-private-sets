import FreshSplit
import GridFamily
import GridSplit

namespace Deletion.GridCover
set_option autoImplicit false
open Finset Residues

/-- All indices of the split are labelled by their residues modulo u.
The old set, selected modulus and split moduli are outside the quantifier over Y. -/
structure Prescribed (u w k z : ℕ) (D : Finset ℕ) (e : ℕ) (m : ℕ → ℕ) : Prop where
  size : D.card = k
  irr : IRR D
  period_eq : D.lcm id = e*w
  distinguished : e ∈ D
  weight_eq : Digit.F (D.lcm id) + w = k + Digit.F w
  legal : Legal D e u m
  realize : ∀ Y ⊆ range w, Y.card = z → ∃ a : ℕ → ℤ, Covers D a ∧ a e = 0 ∧
    (∀ t : ℤ, Hole (D.erase e) a ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)]) ∧
    (∀ x : ℤ, (∃ n ∈ D.erase e, Hits a n x) ∨ ∃ b : ℕ, b < u ∧ Hit e m b x) ∧
    (essentialRows (fun x => ∃ n ∈ D.erase e, Hits a n x) e u m).card =
      u/(u.gcd w) * (classes (u.gcd w) Y).card
  exact_range : ∀ J : ℕ,
    (∃ Y ⊆ range w, Y.card = z ∧ ∃ a : ℕ → ℤ, Covers D a ∧ a e = 0 ∧
      (∀ t : ℤ, Hole (D.erase e) a ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)]) ∧
      (essentialRows (fun x => ∃ n ∈ D.erase e, Hits a n x) e u m).card = J) ↔
    ∃ t, t ≤ u.gcd w ∧ t ≤ z ∧ z ≤ w/(u.gcd w) * t ∧ J = u/(u.gcd w) * t

/-- The paper threshold works for any two primes satisfying the inequalities. -/
theorem prescribedAt {R L ℓ u w k z : ℕ}
    (per : Frame.Period (R-1) L) (hp : R.Prime) (hl : ℓ.Prime)
    (hu : 2 ≤ u) (wp : 0 < w) (lw : w < ℓ) (lu : u < ℓ) (lr : ℓ < R)
    (hk : Prefix.threshold R L u w ≤ k) (zp : 1 ≤ z) (zw : z ≤ w) :
    ∃ D m, Prescribed u w k z D (Prefix.period R L u w k * R) m := by
  let M := Prefix.period R L u w k
  have up : 0 < u := by omega
  have mp : 0 < M := (paperSuitable per hp hl hu wp lw lu lr (show M = _ from rfl)).mp
  have power : ℓ^(w+u) ∣ M :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (per.div ℓ hl.pos (by omega)) (w+u)) _
  obtain ⟨D,sz,irr,lc,top,types,real⟩ := fixedFamily per hp hl hu wp lw lu lr hk zp zw
  obtain ⟨m,legal⟩ := freshSplit mp hp hl hu wp lw lu lr power types
  refine ⟨D,m,sz,irr,lc,top,by rw [lc];exact paperWeight per hp wp hk,legal,?_,
    fixedRange up legal.shape real⟩
  intro Y ys yz
  obtain ⟨a,cov,zero,priv⟩ := real Y ys yz
  have s := toSplit cov zero priv up legal.shape
  exact ⟨a,cov,zero,priv,s.covers,s.count⟩

/-- No prime, period, construction, or realization hypotheses remain. -/
theorem prescribed (u w : ℕ) (hu : 2 ≤ u) (wp : 0 < w) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ z : ℕ, 1 ≤ z → z ≤ w →
      ∃ D e m, Prescribed u w k z D e m := by
  obtain ⟨ℓ,R,L,per,hp,hl,lw,lu,lr,_⟩ := parameters u w
  refine ⟨Prefix.threshold R L u w,?_⟩
  intro k hk z zp zw
  obtain ⟨D,m,h⟩ := prescribedAt per hp hl hu wp lw lu lr hk zp zw
  exact ⟨D,_,m,h⟩

#print axioms prescribedAt
#print axioms prescribed
end Deletion.GridCover
