import GridRealize
import JointRange

namespace Deletion.GridCover
set_option autoImplicit false
open Finset Residues

variable {D Y : Finset ℕ} {a : ℕ → ℤ} {e u w z : ℕ} {m : ℕ → ℕ}

/-- The union in the abstract count is exactly the union of the retained
    old congruences, with their actual moduli and residues. -/
theorem toSplit (cov : Covers D a) (zero : a e = 0)
    (priv : ∀ t : ℤ, Hole (D.erase e) a ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)])
    (up : 0 < u)
    (shape : ∀ b : ℕ, b < u → ∃ d c : ℕ, 0 < d ∧ e = d*c ∧ m b = d*u ∧ c.Coprime u) :
    Split (fun x => ∃ n ∈ D.erase e, Hits a n x) e u w m Y := by
  refine ⟨up,?_,priv,shape⟩
  intro x miss
  obtain ⟨n,hn,hit⟩ := cov x
  have eq : n = e := by
    by_contra ne
    exact miss ⟨n,mem_erase.mpr ⟨ne,hn⟩,hit⟩
  subst n
  rw [Hits,zero] at hit
  have dv := Int.modEq_iff_dvd.mp hit.symm
  rw [sub_zero] at dv
  exact dv

/-- The range for a single fixed set D of input moduli, with every
    admissible private set witnessed by an actual residue assignment. -/
theorem fixedRange (up : 0 < u)
    (shape : ∀ b : ℕ, b < u → ∃ d c : ℕ, 0 < d ∧ e = d*c ∧ m b = d*u ∧ c.Coprime u)
    (realize : ∀ Y ⊆ range w, Y.card = z → ∃ a : ℕ → ℤ, Covers D a ∧ a e = 0 ∧
      ∀ t : ℤ, Hole (D.erase e) a ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)])
    (J : ℕ) :
    (∃ Y ⊆ range w, Y.card = z ∧ ∃ a : ℕ → ℤ, Covers D a ∧ a e = 0 ∧
      (∀ t : ℤ, Hole (D.erase e) a ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)]) ∧
      (essentialRows (fun x => ∃ n ∈ D.erase e, Hits a n x) e u m).card = J) ↔
    ∃ t, t ≤ u.gcd w ∧ t ≤ z ∧ z ≤ w/(u.gcd w) * t ∧ J = u/(u.gcd w) * t := by
  have eq := rangeClasses (Nat.gcd_pos_of_pos_left w up) (Nat.gcd_dvd_right u w) z
  constructor
  · rintro ⟨Y,sub,sz,a,cov,zero,priv,rfl⟩
    obtain ⟨l,r,c⟩ := (eq (classes (u.gcd w) Y).card).mp ⟨Y,sub,sz,rfl⟩
    exact ⟨_,l,r,c,(toSplit cov zero priv up shape).count⟩
  · rintro ⟨t,l,r,c,rfl⟩
    obtain ⟨Y,sub,sz,ct⟩ := (eq t).mpr ⟨l,r,c⟩
    obtain ⟨a,cov,zero,priv⟩ := realize Y sub sz
    exact ⟨Y,sub,sz,a,cov,zero,priv,by rw [(toSplit cov zero priv up shape).count,ct]⟩

#print axioms toSplit
#print axioms fixedRange
end Deletion.GridCover
