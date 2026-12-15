import Prescribed

namespace Deletion.GridCover
set_option autoImplicit false
open Finset Residues

/-- Fill each fibre independently by its first n r representatives. -/
theorem fibreVector {g w z : ℕ} (gp : 0 < g) (dv : g ∣ w)
    (n : ℕ → ℕ) (cap : ∀ r < g, n r ≤ w/g) (total : ∑ r ∈ range g, n r = z) :
    ∃ Y ⊆ range w, Y.card = z ∧
      (∀ r < g, (Y.filter (fun y => y % g = r)).card = n r) ∧
      classes g Y = (range g).filter (fun r => 0 < n r) := by
  let f (r : ℕ) := (range (n r)).image (fun t => r + t*g)
  have size (r : ℕ) : (f r).card = n r := by
    have inj : Function.Injective (fun t => r + t*g) :=
      fun _ _ e => Nat.mul_right_cancel gp (Nat.add_left_cancel e)
    unfold f
    rw [card_image_of_injective _ inj,card_range]
  have loc {r y : ℕ} (hr : r ∈ range g) (hy : y ∈ f r) : y < w ∧ y % g = r := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact (mem_lifts gp dv (mem_range.mp hr)).mp
      (mem_image.mpr ⟨t,range_mono (cap r (mem_range.mp hr)) ht,rfl⟩)
  have dis : Set.PairwiseDisjoint (↑(range g) : Set ℕ) f := by
    intro r hr s hs ne
    exact disjoint_left.mpr fun _ hy hz => ne ((loc hr hy).2.symm.trans (loc hs hz).2)
  let Y := (range g).biUnion f
  have slice (r : ℕ) (hr : r < g) : (Y.filter (fun y => y % g = r)).card = n r := by
    rw [← size r]
    apply congrArg Finset.card
    ext y
    rw [mem_filter]
    constructor
    · rintro ⟨hy,e⟩
      obtain ⟨s,hs,ys⟩ := mem_biUnion.mp hy
      exact ((loc hs ys).2.symm.trans e) ▸ ys
    · intro hy
      exact ⟨mem_biUnion.mpr ⟨r,mem_range.mpr hr,hy⟩,(loc (mem_range.mpr hr) hy).2⟩
  refine ⟨Y,?_,?_,slice,?_⟩
  · intro y hy
    obtain ⟨r,hr,yr⟩ := mem_biUnion.mp hy
    exact mem_range.mpr (loc hr yr).1
  · unfold Y
    rw [card_biUnion dis]
    simp only [size,total]
  · ext r
    rw [classes,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨Nat.mod_lt _ gp,?_⟩
      rw [← slice _ (Nat.mod_lt y gp)]
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    · rintro ⟨hr,pos⟩
      rw [← slice r hr] at pos
      obtain ⟨y,hy⟩ := card_pos.mp pos
      exact ⟨y,mem_filter.mp hy⟩

/-- Any admissible vector of private fibre sizes is attained on the same
    input and split moduli. The support determines the essential-row count. -/
theorem Prescribed.fibreSizes {u w k z e : ℕ} {D : Finset ℕ} {m : ℕ → ℕ}
    (h : Prescribed u w k z D e m) (up : 0 < u) (n : ℕ → ℕ)
    (cap : ∀ r < u.gcd w, n r ≤ w/(u.gcd w))
    (total : ∑ r ∈ range (u.gcd w), n r = z) :
    ∃ Y ⊆ range w, Y.card = z ∧
      (∀ r < u.gcd w, (Y.filter (fun y => y % (u.gcd w) = r)).card = n r) ∧
      ∃ a : ℕ → ℤ, Covers D a ∧ a e = 0 ∧
        (∀ t : ℤ, Hole (D.erase e) a ((e:ℤ)*t) ↔ ∃ y ∈ Y, t ≡ (y:ℤ) [ZMOD (w:ℤ)]) ∧
        (∀ x : ℤ, (∃ i ∈ D.erase e, Hits a i x) ∨ ∃ b : ℕ, b < u ∧ Hit e m b x) ∧
        (essentialRows (fun x => ∃ i ∈ D.erase e, Hits a i x) e u m).card =
          u/(u.gcd w) * ((range (u.gcd w)).filter (fun r => 0 < n r)).card := by
  obtain ⟨Y,ys,sz,vec,supp⟩ := fibreVector (Nat.gcd_pos_of_pos_left w up)
    (Nat.gcd_dvd_right u w) n cap total
  obtain ⟨a,cov,zero,priv,split,count⟩ := h.realize Y ys sz
  rw [supp] at count
  exact ⟨Y,ys,sz,vec,a,cov,zero,priv,split,count⟩

#print axioms fibreVector
#print axioms Prescribed.fibreSizes
end Deletion.GridCover
