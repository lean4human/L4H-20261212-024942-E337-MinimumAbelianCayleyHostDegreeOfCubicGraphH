import Shape
import Table
namespace CubicHost
variable {A : Type} [AddCommGroup A]
theorem model_of_signs (S : Finset A) (hz : 0 ∉ S) (hc : S.card = 6)
    (big : large S) (X : List A) (steps : List Vec)
    (len : steps.length = 6)
    (gen : ∀ s, s ∈ S ↔ s ∈ steps.map (dot X)) :
    Model S X steps := by
  classical
  refine ⟨big,fun s => (gen s).trans List.mem_map,?_⟩
  have h : (steps.map (dot X)).toFinset = S := by
    ext x
    exact List.mem_toFinset.trans (gen x).symm
  have h' : (steps.map (dot X)).Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑(steps.map (dot X)) : Multiset A))).mp
    change (steps.map (dot X)).toFinset.card = (steps.map (dot X)).length
    rw [h,hc,List.length_map,len]
  have z : dot X [] = 0 := by cases X <;> rfl
  rw [List.map_cons,List.nodup_cons,z,← gen]
  exact ⟨hz,h'⟩

omit [AddCommGroup A] in
theorem unpack {P : List A} {n : ℕ} (h : P.length = n+1) :
    ∃ a Q, P = a::Q ∧ Q.length = n := by
  cases P with
  | nil => simp at h
  | cons a Q => exact ⟨a,Q,rfl,by simpa using h⟩
end CubicHost
