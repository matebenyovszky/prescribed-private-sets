import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/- Common definitions for the construction and its finite example. -/
namespace Deletion
set_option autoImplicit false

def Hits (r : ℕ → ℤ) (m : ℕ) (x : ℤ) : Prop := x ≡ r m [ZMOD (m : ℤ)]
def Hole (U : Finset ℕ) (a : ℕ → ℤ) (z : ℤ) := ¬ ∃ m ∈ U, Hits a m z
def Good (U : Finset ℕ) : Prop := ∀ m ∈ U, 1 < m

def Covers (D : Finset ℕ) (r : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, ∃ m ∈ D, Hits r m x

def Minimal (D : Finset ℕ) (r : ℕ → ℤ) : Prop :=
  Covers D r ∧ ∀ m ∈ D, ∃ x : ℤ, Hits r m x ∧ ∀ n ∈ D, Hits r n x → n = m

theorem extractMinimal {D : Finset ℕ} {r : ℕ → ℤ} (hc : Covers D r) :
    ∃ V ⊆ D, Minimal V r := by
  classical
  let F := D.powerset.filter (fun T => Covers T r)
  have he : D ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hc⟩
  obtain ⟨V,hV,small⟩ := Finset.exists_min_image F Finset.card ⟨D,he⟩
  obtain ⟨hsub,cov⟩ := Finset.mem_filter.mp hV
  have sub := Finset.mem_powerset.mp hsub
  refine ⟨V,sub,cov,?_⟩
  intro m hm
  by_contra hn
  have c : Covers (V.erase m) r := by
    intro x
    by_contra hnone
    obtain ⟨n,hv,hit⟩ := cov x
    have only : ∀ i ∈ V, Hits r i x → i = m := by
      intro i hi hx
      by_contra ine
      exact hnone ⟨i,Finset.mem_erase.mpr ⟨ine,hi⟩,hx⟩
    exact hn ⟨x, (only n hv hit) ▸ hit, only⟩
  have hin : V.erase m ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) sub),c⟩
  exact (not_le_of_gt (Finset.card_lt_card (Finset.erase_ssubset hm))) (small _ hin)

def MIN (U : Finset ℕ) : Prop := ∃ a, Minimal U a
def Reducible (D : Finset ℕ) := ∃ T, T ⊂ D ∧ ∃ c, Covers T c
def IRR (D : Finset ℕ) := Good D ∧ (∃ r, Covers D r) ∧ ¬ Reducible D

theorem IRR.minimal {D : Finset ℕ} (h : IRR D) : MIN D := by
  obtain ⟨a,ma⟩ := h.2.1
  obtain ⟨V,sub,mv⟩ := extractMinimal ma
  have eq : V = D := by
    by_contra ne
    exact h.2.2 ⟨V,Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩,a,mv.1⟩
  subst V
  exact ⟨a,mv⟩


namespace Block
variable {m : ℕ}
def shift (N : ℕ) (x : ℤ) (i : ℕ) : ℤ := x + ↑(N*i)

theorem stays {N : ℕ} (dv : m ∣ N) (x : ℤ) (i : ℕ) :
    shift N x i ≡ x [ZMOD (m:ℤ)] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, shift, add_sub_cancel_left]
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left dv i)

end Block

namespace Five
def modFin (z : ℤ) (m : ℕ) (pos : 0 < m) : Fin m :=
  ⟨(z%(m:ℤ)).toNat,by
    have := Int.emod_lt_of_pos z (show 0 < (m:ℤ) by omega)
    omega⟩

lemma modVal (z : ℤ) (m : ℕ) (pos : 0 < m) :
    ((modFin z m pos).val:ℤ) = z%(m:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

end Five

namespace Digit
def F (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, N.factorization p * (p-1)
end Digit

end Deletion

namespace Deletion.Frame
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Least common multiple of 1,...,x specified by its universal property. -/
structure Period (x N : ℕ) : Prop where
  pos : 0 < N
  div : ∀ m : ℕ, 0 < m → m ≤ x → m ∣ N
  least : ∀ M : ℕ, (∀ m : ℕ, 0 < m → m ≤ x → m ∣ M) → N ∣ M

variable {x N p j : ℕ}

theorem Period.bound (per : Period x N) (hp : p.Prime) (dv : p^(j+1) ∣ N) :
    p^(j+1) ≤ x := by
  by_contra h
  have pd : p ∣ N := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) dv
  obtain ⟨Q,hq⟩ := pd
  have nq : N ∣ Q := by
    apply per.least
    intro m mp mx
    obtain ⟨t,mt⟩ := per.div m mp mx
    have pt : p ∣ t := by
      by_contra nt
      have cp := (hp.coprime_iff_not_dvd.mpr nt).pow_left (j+1)
      have := Nat.le_of_dvd mp (cp.dvd_of_dvd_mul_right (mt ▸ dv : p^(j+1) ∣ m*t))
      omega
    obtain ⟨u,tu⟩ := pt
    refine ⟨u,Nat.mul_left_cancel hp.pos ?_⟩
    rw [← hq,mt,tu,Nat.mul_left_comm]
  have qp : 0 < Q := Nat.pos_of_ne_zero (fun e => per.pos.ne' (by rw [hq,e,mul_zero]))
  have a := Nat.le_of_dvd qp nq
  have b := Nat.mul_lt_mul_of_pos_right hp.one_lt qp
  rw [one_mul,← hq] at b
  omega

end Deletion.Frame

#print axioms Deletion.IRR.minimal
#print axioms Deletion.Frame.Period.bound
