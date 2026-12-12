import Mathlib

-- The vertices a, b, c, d, s of a copy of J have indices 0 through 4.
def subdividedK4Adj (u v : Fin 5) : Prop :=
  u ≠ v ∧
    ((u < 4 ∧ v < 4 ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) ∨
      (u = 4 ∧ (v = 2 ∨ v = 3)) ∨
      (v = 4 ∧ (u = 2 ∨ u = 3)))

-- The central vertex z is none. Each other vertex belongs to one of three copies.
def hAdj : Option (Fin 3 × Fin 5) → Option (Fin 3 × Fin 5) → Prop
  | none, none => False
  | none, some (_, v) => v = 4
  | some (_, u), none => u = 4
  | some (i, u), some (j, v) => i = j ∧ subdividedK4Adj u v

def isHCayleyConnectionSet {A : Type} [AddCommGroup A] (S : Finset A) : Prop :=
  0 ∉ S ∧ (∀ a : A, a ∈ S ↔ -a ∈ S) ∧
    ∃ f : Option (Fin 3 × Fin 5) ↪ A,
      ∀ u v : Option (Fin 3 × Fin 5), hAdj u v ↔ f u - f v ∈ S

def hHasAbelianCayleyHostDegree (d : ℕ) : Prop :=
  ∃ (A : Type) (instA : AddCommGroup A) (_finite : Finite A) (S : Finset A),
    @isHCayleyConnectionSet A instA S ∧ S.card = d

def wishpool_target_prop : Prop :=
  ∃ d : ℕ,
    (d = 6 ∨ d = 7 ∨ d = 8) ∧
    hHasAbelianCayleyHostDegree d ∧
    ∀ k : ℕ, hHasAbelianCayleyHostDegree k → d ≤ k
