import Target
namespace CubicHost
abbrev Vtx := Option (Fin 3 × Fin 5)
theorem succHost {n : ℕ} (h : hHasAbelianCayleyHostDegree n) :
    hHasAbelianCayleyHostDegree (n+1) := by
  classical
  obtain ⟨A,inst,fin,S,⟨hzero,hsym,⟨f,hf⟩⟩,hc⟩ := h
  let g : A ↪ A × ZMod 2 := ⟨fun x => (x,0),fun _ _ h => congrArg Prod.fst h⟩
  have gdef (a : A) : g a = (a,0) := rfl
  let T := insert ((0,1) : A × ZMod 2) (S.map g)
  have mem (a : A) (b : ZMod 2) :
      (a,b) ∈ T ↔ (a = 0 ∧ b = 1) ∨ (a ∈ S ∧ b = 0) := by
    simp [T, Finset.mem_map,gdef,eq_comm (a := (0 : ZMod 2))]
  have h1 : (-1 : ZMod 2) = 1 := by decide
  refine ⟨A × ZMod 2,inferInstance,inferInstance,T,⟨?_,?_,⟨f.trans g,?_⟩⟩,?_⟩
  · change (0,0) ∉ T
    simp [mem,hzero]
  · rintro ⟨a,b⟩
    change (a,b) ∈ T ↔ (-a,-b) ∈ T
    rw [mem,mem,neg_eq_zero,neg_eq_zero,neg_eq_iff_eq_neg,h1,← hsym]
  · intro u v
    change hAdj u v ↔ (f u - f v,(0:ZMod 2) - 0) ∈ T
    simp [mem,hf]
  · have out : ((0,1) : A × ZMod 2) ∉ S.map g := by
      simp [Finset.mem_map,gdef]
    unfold T
    rw [Finset.card_insert_of_notMem out,Finset.card_map,hc]

theorem enough (reject : ¬ hHasAbelianCayleyHostDegree 6)
    (upper : hHasAbelianCayleyHostDegree 7) : (∃ d : ℕ, (d = 6 ∨ d = 7 ∨ d = 8) ∧ hHasAbelianCayleyHostDegree d ∧ ∀ k : ℕ, hHasAbelianCayleyHostDegree k → d ≤ k) := by
  refine ⟨7,Or.inr (Or.inl rfl),upper,?_⟩
  intro n hn
  by_contra! hlt
  have grow (m : ℕ) (h : n ≤ m) : hHasAbelianCayleyHostDegree m := by
    induction m, h using Nat.le_induction with
    | base => exact hn
    | succ m h ih => exact succHost ih
  exact reject (grow 6 (by omega))
end CubicHost
