import Pad
namespace CubicHost
variable {A : Type} [AddCommGroup A]
structure Arm (S : Finset A) (t : A) where
  b : A
  c : A
  d : A
  s : A
  edges : b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ c-b ∈ S ∧ d-b ∈ S ∧ s-c ∈ S ∧ s-d ∈ S
  tip : t ∈ S
  missing : ∀ w ∈ [s,s-b,c-d,t-s,t+b-s,t+c-s,t+d-s], w ≠ 0 ∧ w ∉ S
def large (S : Finset A) : Prop :=
  ∀ U : Finset A, 0 ∈ U → (∀ u ∈ U, ∀ s ∈ S, u+s ∈ U) → 16 ≤ U.card
def forbidden (S : Finset A) : Prop :=
  ∀ t : Fin 3 → A, (∀ i, Nonempty (Arm S (t i))) →
    ∃ i j, i ≠ j ∧ (t i - t j = 0 ∨ t i - t j ∈ S)
theorem reduceSix
    (h : ∀ (B : Type) [AddCommGroup B] (S : Finset B),
      0 ∉ S → (∀ x, x ∈ S ↔ -x ∈ S) → S.card = 6 → large S → forbidden S) :
    ¬ hHasAbelianCayleyHostDegree 6 := by
  rintro ⟨B,inst,fin,S,⟨zero,sym,⟨f,hf⟩⟩,card⟩
  let x (i : Fin 3) (j : Fin 5) := f (some (i,j))
  let t (i : Fin 3) := x i 4 - f none
  have sep (u v) (huv : u ≠ v) (no : ¬ hAdj u v) : f u - f v ≠ 0 ∧ f u - f v ∉ S :=
    ⟨fun e => huv (f.injective (sub_eq_zero.mp e)),fun e => no ((hf u v).mpr e)⟩
  have arms (i : Fin 3) : Nonempty (Arm S (t i)) := by
    refine ⟨⟨x i 1-x i 0,x i 2-x i 0,x i 3-x i 0,x i 4-x i 0,?_,?_,?_⟩⟩
    · simp only [sub_sub_sub_cancel_right,x,← hf,hAdj,subdividedK4Adj]
      repeat' first | apply And.intro | decide
    · exact (hf _ _).mp rfl
    · have aux (j : Fin 5) :
          t i + (x i j-x i 0) - (x i 4-x i 0) = x i j - f none := by unfold t; abel
      have base : t i - (x i 4-x i 0) = x i 0 - f none := by unfold t; abel
      intro w hw
      simp only [aux,base,sub_sub_sub_cancel_right,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        unfold x <;> apply sep <;> simp [hAdj,subdividedK4Adj]
  have big : large S := by
    classical
    intro U hu step
    have grow (v w) (hv : f v - f none ∈ U) (he : hAdj w v) : f w - f none ∈ U := by
      simpa only [add_comm (f v - f none),sub_add_sub_cancel] using
        step _ hv _ ((hf w v).mp he)
    have allV (v) : f v - f none ∈ U := by
      have root : f none - f none ∈ U := by simpa using hu
      rcases v with _|⟨i,j⟩
      · exact root
      have s := grow none (some (i,4)) root rfl
      have c := grow _ (some (i,2)) s (by simp [hAdj,subdividedK4Adj])
      have d := grow _ (some (i,3)) s (by simp [hAdj,subdividedK4Adj])
      fin_cases j
      · exact grow _ _ c (by simp [hAdj,subdividedK4Adj])
      · exact grow _ _ c (by simp [hAdj,subdividedK4Adj])
      · exact c
      · exact d
      · exact s
    let g : Vtx ↪ B := ⟨fun v => f v - f none, fun _ _ e => f.injective (sub_left_inj.mp e)⟩
    have sub : Finset.univ.map g ⊆ U := by
      intro y hy
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
      exact allV v
    have hh := Finset.card_le_card sub
    simpa [Vtx] using hh
  obtain ⟨i,j,hij,bad⟩ := h B S zero sym card big t arms
  have a := sep (some (i,4)) (some (j,4)) (by simp [hij]) (by simp [hAdj,hij])
  simp only [t,x,sub_sub_sub_cancel_right] at bad
  exact bad.elim a.1 a.2
end CubicHost
