import Target
namespace CubicHost
abbrev G := ZMod 7 × ZMod 10
abbrev V := Option (Fin 3 × Fin 5)
def steps : Finset G := {(1,0),(6,0),(2,0),(5,0),(0,1),(0,9),(0,5)}
def label : V → G
  | none => (0,0)
  | some (i,u) => (![3,4,2,5,0] u, ![1,9,5] i)
instance (u v : Fin 5) : Decidable (subdividedK4Adj u v) := by
  unfold subdividedK4Adj
  infer_instance
instance (x y : V) : Decidable (hAdj x y) := by
  cases x with
  | none => cases y with
    | none => exact isFalse id
    | some q => rcases q with ⟨i,v⟩; exact inferInstanceAs (Decidable (v = 4))
  | some p =>
    rcases p with ⟨i,u⟩
    cases y with
    | none => exact inferInstanceAs (Decidable (u = 4))
    | some q => rcases q with ⟨j,v⟩; exact inferInstanceAs (Decidable (i = j ∧ subdividedK4Adj u v))
theorem upper : hHasAbelianCayleyHostDegree 7 := by
  have inj : ∀ x y : V, label x = label y → x = y := by decide +kernel
  refine ⟨G,inferInstance,inferInstance,steps,⟨?_,?_,⟨⟨label,fun {x y} => inj x y⟩,?_⟩⟩,?_⟩
  · decide +kernel
  · decide +kernel
  · change ∀ x y : V, hAdj x y ↔ label x - label y ∈ steps
    decide +kernel
  · decide +kernel
end CubicHost
