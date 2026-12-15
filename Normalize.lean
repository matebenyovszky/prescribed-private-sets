import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
namespace Residues
set_option autoImplicit false
open Finset

/-- A common translation by L*t attains exactly one class modulo gcd(L,m). -/
theorem orbit (L m : ℕ) (x y : ℤ) :
    (∃ t : ℤ, x + (L:ℤ)*t ≡ y [ZMOD (m:ℤ)]) ↔ x ≡ y [ZMOD (L.gcd m : ℤ)] := by
  constructor
  · rintro ⟨t,h⟩
    have d := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right L m)) h
    apply Int.ModEq.trans _ d
    rw [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left L m)) _
  · intro h
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
    refine ⟨L.gcdA m*z,Int.modEq_iff_dvd.mpr ⟨L.gcdB m*z,?_⟩⟩
    rw [Nat.gcd_eq_gcd_ab] at hz
    rw [show y = x + ((L:ℤ) * L.gcdA m + (m:ℤ) * L.gcdB m)*z by omega]
    ring

/-- One step of the translation reduction. For all previously processed
rows the translated assignment defines the very same congruence classes. -/
theorem normalize (L m : ℕ) (mp : 0 < m) (a : ℤ) :
    ∃ (r : Fin (L.gcd m)) (t : ℤ),
      (a+t ≡ (r.val:ℤ) [ZMOD (m:ℤ)]) ∧
      ∀ d : ℕ, d ∣ L → ∀ x : ℤ, x+t ≡ x [ZMOD (d:ℤ)] := by
  have gp : 0 < (L.gcd m : ℤ) := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right L mp)
  have lo := Int.emod_nonneg a gp.ne'
  have hi := Int.emod_lt_of_pos a gp
  let r : Fin (L.gcd m) := ⟨(a%(L.gcd m:ℤ)).toNat,by omega⟩
  have h : a ≡ (r.val:ℤ) [ZMOD (L.gcd m:ℤ)] := by
    unfold r Int.ModEq
    simp only [Int.toNat_of_nonneg lo,Int.emod_emod]
  obtain ⟨t,ht⟩ := (orbit L m a r.val).mpr h
  refine ⟨r,(L:ℤ)*t,ht,?_⟩
  intro d dv x
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dv) _

/-- Normalize a whole list at once. The result is a single translation,
so it preserves arbitrary simultaneous coverage and private witnesses. -/
def Canonical (L : ℕ) (a : ℕ → ℤ) : List ℕ → Prop
  | [] => True
  | m :: ms => (∃ r : Fin (L.gcd m), a m ≡ (r.val:ℤ) [ZMOD (m:ℤ)]) ∧
      Canonical (Nat.lcm L m) a ms

theorem normalizeAll (ms : List ℕ) (h : ∀ m ∈ ms, 0 < m) (a : ℕ → ℤ) (L : ℕ) :
    ∃ t : ℤ, Canonical L (fun m => a m + t) ms ∧
      ∀ d : ℕ, d ∣ L → ∀ x : ℤ, x+t ≡ x [ZMOD (d:ℤ)] := by
  induction ms generalizing a L with
  | nil => exact ⟨0,True.intro,fun d _ x => by rw [add_zero]⟩
  | cons m ms ih =>
    obtain ⟨r,t,hit,stay⟩ := normalize L m (h m List.mem_cons_self) (a m)
    obtain ⟨s,can,fix⟩ := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
      (fun n => a n + t) (Nat.lcm L m)
    refine ⟨t+s,⟨⟨r,?_⟩,?_⟩,?_⟩
    · change a m + (t+s) ≡ (r.val:ℤ) [ZMOD (m:ℤ)]
      rw [← add_assoc]
      exact (fix m (Nat.dvd_lcm_right _ _) _).trans hit
    · simpa only [add_assoc] using can
    · intro d dv x
      rw [← add_assoc]
      exact (fix d (dvd_trans dv (Nat.dvd_lcm_left _ _)) _).trans (stay d dv x)

#print axioms orbit
#print axioms normalizeAll
end Residues
