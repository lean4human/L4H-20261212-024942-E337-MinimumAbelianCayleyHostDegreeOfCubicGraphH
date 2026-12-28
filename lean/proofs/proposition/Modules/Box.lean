import Large
namespace CubicHost
variable {A : Type} [AddCommGroup A] {S : Finset A}
open scoped Classical
noncomputable def extend (U : Finset A) (x : A) := U ∪ U.image (· + x)
theorem extend_card (U : Finset A) (x : A) : (extend U x).card ≤ U.card + U.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
theorem extend_sub (U : Finset A) (x : A) : U ⊆ extend U x := Finset.subset_union_left
theorem extend_mem (U : Finset A) (x : A) (hx : 0 ∈ U) : x ∈ extend U x := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,hx,zero_add x⟩)
theorem extend_closed (U : Finset A) (x : A) (hx : -x = x)
    (h : ∀ a ∈ U, ∀ b ∈ U, a-b ∈ U) :
    ∀ a ∈ extend U x, ∀ b ∈ extend U x, a-b ∈ extend U x := by
  intro a ha b hb
  have add (u v : A) (hu : u ∈ U) (hv : v ∈ U) : u-v+x ∈ extend U x :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h u hu v hv))
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact extend_sub U x (h a ha b hb)
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    rw [← sub_sub,sub_eq_add_neg (a-v),hx]
    exact add a v ha hv
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [add_sub_right_comm]
    exact add u b hu hb
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [add_sub_add_right_eq_sub]
    exact extend_sub U x (h u hu v hv)
theorem box (b c d : A) (ib : -b=b) (ic : -c=c) (id' : -d=d) :
    ∃ U : Finset A, U.card ≤ 8 ∧ 0 ∈ U ∧ b ∈ U ∧ c ∈ U ∧ d ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, x-y ∈ U := by
  let B := extend {0} b
  let C := extend B c
  have z : (0:A) ∈ ({0} : Finset A) := by simp
  have zB := extend_sub _ b z
  have zC := extend_sub _ c zB
  refine ⟨extend C d,?_,extend_sub _ d zC,extend_sub _ d (extend_sub _ c (extend_mem _ b z)),
    extend_sub _ d (extend_mem _ c zB),extend_mem _ d zC,?_⟩
  · have h1 : B.card ≤ 2 := by simpa using extend_card ({0} : Finset A) b
    have h2 : C.card ≤ B.card+B.card := extend_card B c
    have h3 := extend_card C d
    omega
  · exact extend_closed _ d id' (extend_closed _ c ic (extend_closed _ b ib (by simp)))
end CubicHost
