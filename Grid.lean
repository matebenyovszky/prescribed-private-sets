import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/- Grid obstruction for Prescribed.md. Inactive indices can carry arbitrary
   coordinate labels. A restricted column can hit only a single first
   coordinate. Nothing is assumed about the other columns on that axis. -/
namespace Grid

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

theorem forced (line : I → X) (col : J → Y)
    (active : I → Prop) (live : J → Prop) (j₀ : J) (x₀ : X)
    (hl : Fintype.card I + 1 = Fintype.card X)
    (hc : Fintype.card J = Fintype.card Y)
    (cover : ∀ x y, (∃ i, active i ∧ line i = x) ∨
      ∃ j, live j ∧ col j = y ∧ (j = j₀ → x = x₀)) :
    (∀ i, active i) ∧ (∀ j, live j) := by
  classical
  have hn : ¬ Function.Surjective line := by
    intro hs
    have := Fintype.card_le_of_surjective line hs
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  have allcols : ∀ y, ∃ j, live j ∧ col j = y := by
    intro y
    rcases cover x y with ⟨i, _, hi⟩ | ⟨j, hj, he, _⟩
    · exact (hx i hi).elim
    · exact ⟨j,hj,he⟩
  have sur : Function.Surjective col := by
    intro y
    obtain ⟨j,_,he⟩ := allcols y
    exact ⟨j,he⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card col).mpr ⟨sur,hc⟩).1
  have need : ∀ t, t ≠ x₀ → ∃ i, active i ∧ line i = t := by
    intro t ht
    rcases cover t (col j₀) with h | ⟨j, _, he, hr⟩
    · exact h
    · exact (ht (hr (inj he))).elim
  let f : Option I → X := fun z => z.elim x₀ line
  have fs : Function.Surjective f := by
    intro t
    by_cases h : t = x₀
    · exact ⟨none,h.symm⟩
    obtain ⟨i,_,hi⟩ := need t h
    exact ⟨some i,hi⟩
  have fi := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨fs,by simpa using hl⟩).1
  constructor
  · intro i
    have ne : line i ≠ x₀ := fun h =>
      (show (some i : Option I) ≠ none from Option.some_ne_none i) (fi h)
    obtain ⟨k,hk,he⟩ := need (line i) ne
    have eq : some k = some i := fi he
    exact Option.some.inj eq ▸ hk
  · intro j
    obtain ⟨k,hk,he⟩ := allcols (col j)
    exact inj he ▸ hk

#print axioms forced
end Grid

