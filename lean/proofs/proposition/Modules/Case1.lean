import Model
import Walk1
import Tips1
namespace CubicHost.Case1
theorem reject {A : Type} [AddCommGroup A] (S : Finset A)
    (hz : 0 ∉ S) (hc : S.card = 6) (big : large S)
    (P I : List A) (hp : P.length = 1) (hi : I.length = 4)
    (inv : ∀ i ∈ I, -i = i)
    (mem : ∀ x, x ∈ S ↔ x ∈ P ∨ -x ∈ P ∨ x ∈ I) : forbidden S := by
  obtain ⟨p0,P0,rfl,hp0⟩ := unpack (n := 0) hp
  have endP := List.length_eq_zero_iff.mp hp0
  subst P0
  obtain ⟨i0,I0,rfl,hi0⟩ := unpack (n := 3) hi
  obtain ⟨i1,I1,rfl,hi1⟩ := unpack (n := 2) hi0
  obtain ⟨i2,I2,rfl,hi2⟩ := unpack (n := 1) hi1
  obtain ⟨i3,I3,rfl,hi3⟩ := unpack (n := 0) hi2
  have endI := List.length_eq_zero_iff.mp hi3
  subst I3
  let X : List A := [p0,i0,i1,i2,i3]
  have m : Model S X steps := by
    apply model_of_signs S hz hc big X steps (by rfl)
    intro z
    rw [mem]
    simp only [X,steps,dot,List.mem_cons,List.not_mem_nil,List.map_cons,List.map_nil,zero_smul,one_smul,neg_one_smul,zero_add,add_zero,neg_eq_iff_eq_neg] ; tauto
  have h : holds X initial := by
    have e0 : (2 : ℤ) • i0 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact inv _ (by simp)
    have e1 : (2 : ℤ) • i1 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact inv _ (by simp)
    have e2 : (2 : ℤ) • i2 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact inv _ (by simp)
    have e3 : (2 : ℤ) • i3 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact inv _ (by simp)
    simp [holds,X,initial,dot,e0,e1,e2,e3]
  exact finish m rows cert verified locked (walk_sound m h allWalk)
end CubicHost.Case1
