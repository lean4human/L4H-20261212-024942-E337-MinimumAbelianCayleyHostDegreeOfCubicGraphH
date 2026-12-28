import Model
import Walk2
import Tips2
namespace CubicHost.Case2
theorem reject {A : Type} [AddCommGroup A] (S : Finset A)
    (hz : 0 ∉ S) (hc : S.card = 6) (big : large S)
    (P I : List A) (hp : P.length = 2) (hi : I.length = 2)
    (inv : ∀ i ∈ I, -i = i)
    (mem : ∀ x, x ∈ S ↔ x ∈ P ∨ -x ∈ P ∨ x ∈ I) : forbidden S := by
  obtain ⟨p0,P0,rfl,hp0⟩ := unpack (n := 1) hp
  obtain ⟨p1,P1,rfl,hp1⟩ := unpack (n := 0) hp0
  have endP := List.length_eq_zero_iff.mp hp1
  subst P1
  obtain ⟨i0,I0,rfl,hi0⟩ := unpack (n := 1) hi
  obtain ⟨i1,I1,rfl,hi1⟩ := unpack (n := 0) hi0
  have endI := List.length_eq_zero_iff.mp hi1
  subst I1
  let X : List A := [p0,p1,i0,i1]
  have m : Model S X steps := by
    apply model_of_signs S hz hc big X steps (by rfl)
    intro z
    rw [mem]
    simp only [X,steps,dot,List.mem_cons,List.not_mem_nil,List.map_cons,List.map_nil,zero_smul,one_smul,neg_one_smul,zero_add,add_zero,neg_eq_iff_eq_neg] ; tauto
  have h : holds X initial := by
    have e0 : (2 : ℤ) • i0 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact inv _ (by simp)
    have e1 : (2 : ℤ) • i1 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact inv _ (by simp)
    simp [holds,X,initial,dot,e0,e1]
  exact finish m rows cert verified locked (walk_sound m h allWalk)
end CubicHost.Case2
