import Normalize
namespace Residues
set_option autoImplicit false
open Finset

def classes (g : ℕ) (Y : Finset ℕ) := Y.image (fun y => y % g)
def lifts (u g r : ℕ) := (range (u/g)).image (fun t => r + t*g)
def labels (u g : ℕ) (Y : Finset ℕ) := (classes g Y).biUnion (lifts u g)

theorem mem_lifts {u g r b : ℕ} (gp : 0 < g) (dv : g ∣ u) (lo : r < g) :
    b ∈ lifts u g r ↔ b < u ∧ b%g = r := by
  constructor
  · intro hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have le := Nat.mul_le_mul_right g (show t+1 ≤ u/g from mem_range.mp ht)
    rw [Nat.add_mul,one_mul,Nat.div_mul_cancel dv] at le
    exact ⟨by omega,by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lo]⟩
  · rintro ⟨lt,rfl⟩
    refine mem_image.mpr ⟨b/g,mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul gp,Nat.div_mul_cancel dv]
      exact lt
    · rw [Nat.mul_comm, Nat.mod_add_div]

theorem mem_labels {u g b : ℕ} (Y : Finset ℕ) (gp : 0 < g) (dv : g ∣ u) :
    b ∈ labels u g Y ↔ b < u ∧ ∃ y ∈ Y, y ≡ b [MOD g] := by
  constructor
  · intro h
    obtain ⟨r,hr,hb⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    obtain ⟨lt,eq⟩ := (mem_lifts gp dv (Nat.mod_lt y gp)).mp hb
    exact ⟨lt,y,hy,eq.symm⟩
  · rintro ⟨lt,y,hy,eq⟩
    exact mem_biUnion.mpr ⟨y%g,mem_image.mpr ⟨y,hy,rfl⟩,
      (mem_lifts gp dv (Nat.mod_lt y gp)).mpr ⟨lt,Eq.symm eq⟩⟩

theorem labelCount {u g : ℕ} (Y : Finset ℕ) (gp : 0 < g) (dv : g ∣ u) :
    (labels u g Y).card = u/g * (classes g Y).card := by
  have bound : ∀ r ∈ classes g Y, r < g := by
    intro r hr
    obtain ⟨y,_,rfl⟩ := mem_image.mp hr
    exact Nat.mod_lt _ gp
  have dis : Set.PairwiseDisjoint (↑(classes g Y) : Set ℕ) (lifts u g) := by
    intro r hr s hs ne
    apply disjoint_left.mpr
    intro m hm hn
    exact ne (((mem_lifts gp dv (bound _ hr)).mp hm).2.symm.trans
      ((mem_lifts gp dv (bound _ hs)).mp hn).2)
  have size (r : ℕ) : (lifts u g r).card = u/g := by
    have inj : Function.Injective (fun t => r + t*g) :=
      fun _ _ e => Nat.mul_right_cancel gp (Nat.add_left_cancel e)
    rw [lifts,card_image_of_injective _ inj,card_range]
  rw [labels,card_biUnion dis]
  simp [size,Nat.mul_comm]

#print axioms labelCount
end Residues
