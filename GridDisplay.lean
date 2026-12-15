import GridCover

namespace Deletion.GridCover
set_option autoImplicit false
open Finset

def lines (R : ℕ) (l : ℕ → ℕ) := ((range R).erase 1).image l
def cols (w : ℕ) (d : ℕ → ℕ) := (range w).image d
def family (R w : ℕ) (P : Finset ℕ) (l d : ℕ → ℕ) := P ∪ lines R l ∪ cols w d

/-- Conditions solely on the moduli and the desired private set.
    No assignment to the lines or columns is assumed. -/
structure Available (M R w : ℕ) (P Y : Finset ℕ) (l d : ℕ → ℕ) : Prop where
  mp : 0 < M
  rp : 1 < R
  wp : 0 < w
  co : R.Coprime w
  ys : Y ⊆ range w
  yn : Y.Nonempty
  li : Set.InjOn l ↑((range R).erase 1)
  ci : Set.InjOn d ↑(range w)
  dist : l 0 = M*R
  lp : ∀ i ∈ (range R).erase 1, period M (l i) = R
  cp : ∀ y ∈ range w, period M (d y) = if y ∈ Y then R*w else w
  disL : Disjoint P (lines R l)
  disC : Disjoint (P ∪ lines R l) (cols w d)


#print axioms Available
end Deletion.GridCover
