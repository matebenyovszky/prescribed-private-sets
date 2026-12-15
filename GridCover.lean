import Grid
import Foundations
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Example120

namespace Deletion.GridCover
set_option autoImplicit false
open Finset
open Block

variable {P L C T : Finset ℕ} {M R w d q : ℕ} {a : ℕ → ℤ} {b : ℤ}

/-- The modulus tested by a row on the fibre b + M c. -/
def period (M d : ℕ) := d / d.gcd M

/-- Under arbitrary assignment, all hits in one fibre agree modulo the
    relative period. The statement includes the case of relative period 1. -/
theorem fibre_hits (mp : 0 < M) {i j : ℕ}
    (hi : Hits a d (shift M b i)) (hj : Hits a d (shift M b j)) :
    i ≡ j [MOD period M d] := by
  let g := d.gcd M
  have gp : 0 < g := Nat.gcd_pos_of_pos_right d mp
  have e : M*i ≡ M*j [MOD d] :=
    Int.natCast_modEq_iff.mp
      (Int.ModEq.add_left_cancel' b (Int.ModEq.trans hi (Int.ModEq.symm hj)))
  have scaled : g*(M/g*i) ≡ g*(M/g*j) [MOD g*(d/g)] := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right d M),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)]
    exact e
  exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_div_gcd_div_gcd gp)
    (Nat.ModEq.mul_left_cancel' gp.ne' scaled)

/-- Choose a coordinate for every row, including those which miss the fibre. -/
theorem coordinates (mp : 0 < M) (qp : 0 < q) (b : ℤ) (a : ℕ → ℤ) :
    ∃ coord : ℕ → Fin q, ∀ d, q ∣ period M d → ∀ i : ℕ,
      Hits a d (shift M b i) → ∀ x : Fin q, i ≡ x.val [MOD q] → coord d = x := by
  classical
  let point (d : ℕ) := if h : ∃ t, Hits a d (shift M b t) then h.choose else 0
  refine ⟨fun d => ⟨point d % q, Nat.mod_lt _ qp⟩,?_⟩
  intro m dv i hit x eq
  have ex : ∃ t, Hits a m (shift M b t) := ⟨i,hit⟩
  have old : Hits a m (shift M b (point m)) := by
    rw [show point m = ex.choose from dif_pos ex]
    exact ex.choose_spec
  have c := (Nat.ModEq.of_dvd dv (fibre_hits mp old hit)).trans eq
  exact Fin.ext (Eq.trans c (Nat.mod_eq_of_lt x.isLt))

/-- The arithmetic data for the grid. The rows are indexed directly by
    their moduli. Neither primality of R nor any lower bound w > 1 is needed. -/
structure Shape (M R w : ℕ) (L C : Finset ℕ) : Prop where
  pos : 0 < M
  width : 0 < w
  co : R.Coprime w
  lines : L.card + 1 = R
  cols : C.card = w
  line : ∀ d ∈ L, R ∣ period M d
  col : ∀ d ∈ C, w ∣ period M d
  restricted : ∃ d ∈ C, R ∣ period M d
  top : M * R ∈ L

def Active (M : ℕ) (T : Finset ℕ) (a : ℕ → ℤ) (b : ℤ) (d : ℕ) : Prop :=
  d ∈ T ∧ ∃ c : ℕ, Hits a d (shift M b c)

/-- Every line and column is present and must meet *each* fibre missed by
    the subfamily selected from the prefix. -/
theorem Shape.allActive (s : Shape M R w L C) (per : ∀ m ∈ P, m ∣ M)
    (sub : T ⊆ P ∪ L ∪ C) (cov : Covers T a) (hole : Hole (T ∩ P) a b) :
    ∀ d ∈ L ∪ C, Active M T a b d := by
  have rp : 0 < R := by rw [← s.lines];omega
  obtain ⟨row,hr⟩ := coordinates s.pos rp b a
  obtain ⟨col,hc⟩ := coordinates s.pos s.width b a
  obtain ⟨d₀,hd,hq⟩ := s.restricted
  let i₀ : C := ⟨d₀,hd⟩
  have hl : Fintype.card L + 1 = Fintype.card (Fin R) := by
    rw [Fintype.card_coe,Fintype.card_fin,s.lines]
  have hw : Fintype.card C = Fintype.card (Fin w) := by
    rw [Fintype.card_coe,Fintype.card_fin,s.cols]
  have fill : ∀ (x : Fin R) (y : Fin w),
      (∃ i : L, Active M T a b i.val ∧ row i.val = x) ∨
      ∃ j : C, Active M T a b j.val ∧ col j.val = y ∧ (j = i₀ → x = row d₀) := by
    intro x y
    obtain ⟨c,cx,cy⟩ := Nat.chineseRemainder s.co x.val y.val
    obtain ⟨d,ht,hit⟩ := cov (shift M b c)
    have act : Active M T a b d := ⟨ht,c,hit⟩
    rcases mem_union.mp (sub ht) with h|cc
    · rcases mem_union.mp h with pp|ll
      · exact (hole ⟨d,mem_inter.mpr ⟨ht,pp⟩,(stays (per _ pp) b c).symm.trans hit⟩).elim
      exact Or.inl ⟨⟨d,ll⟩,act,hr _ (s.line _ ll) c hit x cx⟩
    · refine Or.inr ⟨⟨d,cc⟩,act,hc _ (s.col _ cc) c hit y cy,?_⟩
      intro eq
      have de : d = d₀ := congrArg Subtype.val eq
      rw [de] at hit
      exact (hr _ hq c hit x cx).symm
  obtain ⟨left,right⟩ := Grid.forced (fun i : L => row i.val) (fun j : C => col j.val)
    (fun i => Active M T a b i.val) (fun j => Active M T a b j.val) i₀ (row d₀) hl hw fill
  intro d hd'
  rcases mem_union.mp hd' with l|c
  · exact left ⟨d,l⟩
  · exact right ⟨d,c⟩

/-- Hole information required of the prefix for arbitrary reassignment. -/
def Robust (M : ℕ) (P : Finset ℕ) : Prop :=
  ∀ U ⊆ P, ∀ a : ℕ → ℤ, (∃ x, Hole U a x) ∧
    ((∀ x y, Hole U a x → Hole U a y → x ≡ y [ZMOD (M:ℤ)]) → U = P)

theorem Shape.full (s : Shape M R w L C) (per : ∀ m ∈ P, m ∣ M) (rob : Robust M P)
    (sub : T ⊆ P ∪ L ∪ C) (cov : Covers T a) : T = P ∪ L ∪ C := by
  obtain ⟨⟨b,hb⟩,force⟩ := rob (T ∩ P) inter_subset_right a
  have topHit (x : ℤ) (hx : Hole (T ∩ P) a x) : x ≡ a (M*R) [ZMOD (M:ℤ)] := by
    obtain ⟨_,i,h⟩ := s.allActive per sub cov hx (M*R) (mem_union_left _ s.top)
    exact (stays (dvd_refl M) x i).symm.trans
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) h)
  have old : T ∩ P = P :=
    force (fun x y hx hy => (topHit x hx).trans (topHit y hy).symm)
  refine Subset.antisymm sub ?_
  intro m hm
  rw [union_assoc] at hm
  rcases mem_union.mp hm with pp|extra
  · exact (mem_inter.mp (show m ∈ T ∩ P by rw [old]; exact pp)).1
  · exact (s.allActive per sub cov hb m extra).1

theorem Shape.irr (s : Shape M R w L C) (per : ∀ m ∈ P, m ∣ M) (rob : Robust M P)
    (good : Good (P ∪ L ∪ C)) (display : ∃ a, Covers (P ∪ L ∪ C) a) :
    IRR (P ∪ L ∪ C) := by
  refine ⟨good,display,?_⟩
  rintro ⟨U,lt,a,c⟩
  exact (Finset.ssubset_iff_subset_ne.mp lt).2 (s.full per rob lt.1 c)

#print axioms fibre_hits
#print axioms Shape.allActive
#print axioms Shape.full
#print axioms Shape.irr
end Deletion.GridCover

namespace Residues.Example120
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
open Deletion Deletion.GridCover Finset

def P : Finset ℕ := {2,3,6}
def L : Finset ℕ := {30,5,10,15}
def C : Finset ℕ := {40,120,8,24}
def D : Finset ℕ := P ∪ L ∪ C

def display (s : Bool) : ℕ → ℤ
  | 2 => 1
  | 3 => 1
  | 6 => 2
  | 30 => 0
  | 5 => 2
  | 10 => 8
  | 15 => 9
  | 40 => 16
  | 120 => if s then 36 else 6
  | 8 => if s then 6 else 4
  | 24 => 18
  | _ => 0

def first (i : Fin 2) (j : Fin 3) (k : Fin 6) : ℕ → ℤ
  | 2 => i.val
  | 3 => j.val
  | 6 => k.val
  | _ => 0

/-- All 36 possible residue assignments of the prefix. There is a hole,
    and dropping any one row leaves holes in two different classes. -/
theorem robust : Robust 6 P := by
  have check : ∀ (i : Fin 2) (j : Fin 3) (k : Fin 6),
      (∃ x : Fin 6, ∀ n ∈ P, (x.val:ℤ)%n ≠ first i j k n) ∧
      (∀ m ∈ P, ∃ x y : Fin 6, (x.val:ℤ)%6 ≠ (y.val:ℤ)%6 ∧
        ∀ n ∈ P, n ≠ m → (x.val:ℤ)%n ≠ first i j k n ∧ (y.val:ℤ)%n ≠ first i j k n) := by
    decide +kernel
  intro T ts a
  let i := Five.modFin (a 2) 2 (by decide)
  let j := Five.modFin (a 3) 3 (by decide)
  let k := Five.modFin (a 6) 6 (by decide)
  have eq (n : ℕ) (hn : n ∈ T) : a n % (n:ℤ) = first i j k n := by
    have := ts hn
    simp only [P,mem_insert,mem_singleton] at this
    rcases this with rfl|rfl|rfl
    · exact (Five.modVal (a 2) 2 (by decide)).symm
    · exact (Five.modVal (a 3) 3 (by decide)).symm
    · exact (Five.modVal (a 6) 6 (by decide)).symm
  obtain ⟨⟨x,hx⟩,drop⟩ := check i j k
  constructor
  · refine ⟨x.val,?_⟩
    rintro ⟨n,hn,hit⟩
    exact hx n (ts hn) (Eq.trans hit (eq _ hn))
  intro uniq
  apply Subset.antisymm ts
  intro m hm
  by_contra miss
  obtain ⟨y,z,ne,pair⟩ := drop m hm
  apply ne
  apply uniq
  · rintro ⟨n,hn,hit⟩
    exact (pair n (ts hn) (fun e => miss (e ▸ hn))).1 (Eq.trans hit (eq _ hn))
  · rintro ⟨n,hn,hit⟩
    exact (pair n (ts hn) (fun e => miss (e ▸ hn))).2 (Eq.trans hit (eq _ hn))

theorem grid : Shape 6 5 4 L C := by
  constructor <;> decide +kernel

/-- The union used to count essential rows is exactly the union given by
    the ten displayed residue classes other than the distinguished row. -/
theorem old_iff (s : Bool) (x : ℤ) :
    old s x ↔ ∃ m ∈ D.erase 30, Hits (display s) m x := by
  have eq : D.erase 30 = {2,3,6,5,10,15,40,120,8,24} := by decide +kernel
  rw [eq]
  cases s <;> simp [old,Hits,Int.ModEq,display]

theorem covers (s : Bool) : Covers D (display s) := by
  intro x
  by_cases h : old s x
  · obtain ⟨m,hm,hit⟩ := (old_iff s x).mp h
    exact ⟨m,(mem_erase.mp hm).2,hit⟩
  · obtain ⟨t,rfl⟩ := outside s x h
    refine ⟨30,by decide +kernel,?_⟩
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    change (30:ℤ) ∣ 30*t-0
    rw [sub_zero]
    exact dvd_mul_right _ _

theorem irreducible : IRR D :=
  grid.irr (by decide +kernel) robust (by unfold Good; decide +kernel) ⟨_,covers false⟩

theorem fullExample (s flip : Bool) :
    D.card = 11 ∧ D.lcm id = 120 ∧ IRR D ∧ Covers D (display s) ∧
    (∀ y : ℤ, Hole (D.erase 30) (display s) (30*y) ↔
      ∃ r ∈ Y s, y ≡ (r:ℤ) [ZMOD 4]) ∧ (Y s).card = 2 ∧
    (essentialRows (old s) 30 2 (modulus flip)).card = if s then 1 else 2 := by
  refine ⟨by decide +kernel,by decide +kernel,irreducible,covers s,?_,endpoints s flip⟩
  intro y
  rw [Hole,← old_iff,privateSet]

#print axioms robust
#print axioms irreducible
#print axioms fullExample
end Residues.Example120
