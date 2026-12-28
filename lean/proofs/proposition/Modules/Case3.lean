import Model
import Walk3
import Tips3
namespace CubicHost.Case3
theorem reject {A : Type} [AddCommGroup A] (S : Finset A)
    (hz : 0 ∉ S) (hc : S.card = 6) (big : large S)
    (P I : List A) (hp : P.length = 3) (hi : I.length = 0)
    (_inv : ∀ i ∈ I, -i = i)
    (mem : ∀ x, x ∈ S ↔ x ∈ P ∨ -x ∈ P ∨ x ∈ I) : forbidden S := by
  obtain ⟨p0,P0,rfl,hp0⟩ := unpack (n := 2) hp
  obtain ⟨p1,P1,rfl,hp1⟩ := unpack (n := 1) hp0
  obtain ⟨p2,P2,rfl,hp2⟩ := unpack (n := 0) hp1
  have endP := List.length_eq_zero_iff.mp hp2
  subst P2
  have endI := List.length_eq_zero_iff.mp hi
  subst I
  let X : List A := [p0,p1,p2]
  have m : Model S X steps := by
    apply model_of_signs S hz hc big X steps (by rfl)
    intro z
    rw [mem]
    simp only [X,steps,dot,List.mem_cons,List.not_mem_nil,List.map_cons,List.map_nil,zero_smul,one_smul,neg_one_smul,zero_add,add_zero,neg_eq_iff_eq_neg] ; tauto
  have h : holds X initial := by
    simp [holds,X,initial,dot]
  exact finish m rows cert verified locked (walk_sound m h allWalk)
end CubicHost.Case3
