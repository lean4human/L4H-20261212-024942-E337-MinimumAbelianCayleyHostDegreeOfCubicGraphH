import Binary
namespace CubicHost.Case0
theorem reject {A : Type} [AddCommGroup A] (S : Finset A)
    (hz : 0 ∉ S) (hc : S.card = 6) (big : large S)
    (P I : List A) (hp : P.length = 0) (_hi : I.length = 6)
    (inv : ∀ i ∈ I, -i = i)
    (mem : ∀ x, x ∈ S ↔ x ∈ P ∨ -x ∈ P ∨ x ∈ I) : forbidden S := by
  have e := List.length_eq_zero_iff.mp hp
  subst P
  apply binary_forbidden hz hc _ big
  intro x hx
  exact inv x (by simpa using (mem x).mp hx)
end CubicHost.Case0
