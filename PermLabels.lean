import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

namespace Deletion.GridCover
set_option autoImplicit false
open Finset

private theorem ontoImage {S T : Finset ℕ} (size : S.card = T.card) :
    ∃ f : ℕ → ℕ, S.image f = T := by
  let e : S ≃ T := Finset.equivOfCardEq size
  let f (i : ℕ) := if h : i ∈ S then (e ⟨i,h⟩).val else 0
  refine ⟨f,?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [show f i = (e ⟨i,hi⟩).val from dif_pos hi]
    exact (e ⟨i,hi⟩).property
  · intro hj
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    refine mem_image.mpr ⟨i.val,i.property,?_⟩
    rw [show f i.val = (e i).val from dif_pos i.property,hi]

/-- At fixed cardinality z, enumerate the prescribed set first and its
    complement second. This includes both empty and full prescribed sets. -/
theorem chooseLabels {w z : ℕ} {Y : Finset ℕ} (sub : Y ⊆ range w) (sz : Y.card = z) :
    ∃ l : ℕ → ℕ, Set.InjOn l (↑(range w)) ∧ Y.image l = Icc 1 z ∧
      ((range w) \ Y).image l = Icc (z+1) w ∧ ∀ y ∈ range w, 1 ≤ l y ∧ l y ≤ w := by
  have zw := card_le_card sub
  rw [sz,card_range] at zw
  obtain ⟨f,hf⟩ := ontoImage (S:=Y) (T:=Icc 1 z) (by rw [Nat.card_Icc,sz]; omega)
  obtain ⟨g,hg⟩ := ontoImage (S:=range w \ Y) (T:=Icc (z+1) w)
    (by rw [card_sdiff_of_subset sub,card_range,sz,Nat.card_Icc];omega)
  let l (i : ℕ) := if i ∈ Y then f i else g i
  have lo : Y.image l = Icc 1 z := by
    exact (image_congr (s:=Y) (f:=l) (g:=f) (fun i hi => if_pos hi)).trans hf
  have hi : ((range w) \ Y).image l = Icc (z+1) w := by
    exact (image_congr (s:=range w \ Y) (f:=l) (g:=g)
      (fun i hi => if_neg (mem_sdiff.mp hi).2)).trans hg
  have full : (range w).image l = Icc 1 w := by
    calc
      _ = (Y ∪ (range w \ Y)).image l := by rw [union_sdiff_of_subset sub]
      _ = _ := by
        rw [image_union,lo,hi]
        ext i
        simp only [mem_union,mem_Icc]
        omega
  refine ⟨l,card_image_iff.mp ?_,lo,hi,?_⟩
  · rw [full,Nat.card_Icc,card_range]
    omega
  · intro y hy
    exact mem_Icc.mp (full ▸ mem_image_of_mem l hy)

/-- The columns obtained from any such enumeration have the same modulus
    set, expressed entirely in terms of w, z, R and the base f. -/
theorem columnImage {w z : ℕ} {Y : Finset ℕ} {l : ℕ → ℕ} (sub : Y ⊆ range w)
    (lo : Y.image l = Icc 1 z) (hi : ((range w) \ Y).image l = Icc (z+1) w)
    (f : ℕ → ℕ) (R : ℕ) :
    (range w).image (fun y => f (l y) * (if y ∈ Y then R*w else w)) =
      (Icc 1 z).image (fun i => f i * (R*w)) ∪ (Icc (z+1) w).image (fun i => f i * w) := by
  let c (y : ℕ) := f (l y) * (if y ∈ Y then R*w else w)
  calc
    _ = (Y ∪ (range w \ Y)).image c := by rw [union_sdiff_of_subset sub]
    _ = _ := by
      rw [image_union,← lo,← hi,image_image,image_image]
      apply congrArg₂ (· ∪ ·)
      · apply image_congr
        intro y hy
        simp only [c,Function.comp_apply,if_pos (show y ∈ Y from hy)]
      · apply image_congr
        intro y hy
        simp only [c,Function.comp_apply,if_neg (mem_sdiff.mp hy).2]

#print axioms chooseLabels
#print axioms columnImage
end Deletion.GridCover
