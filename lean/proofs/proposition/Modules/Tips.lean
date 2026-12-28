import Table
namespace CubicHost
variable {A : Type} [AddCommGroup A]
def bad3 (steps : List Vec) (r : Row) (x y z : Vec) (c : Check) : Bool :=
  check r.rel [difference x y,difference x z,difference y z] ([]::steps) c
def blocked (steps : List Vec) (r : Row) (cs : List Check) : Bool :=
  let tips := r.tips
  tips.all fun x => tips.all fun y => tips.all fun z =>
    cs.any fun c => bad3 steps r x y z c
theorem blocked_sound {S : Finset A} {X : List A} {steps : List Vec}
    (m : Model S X steps) (r : Row) (cs : List Check)
    (ok : blocked steps r cs = true) (t : Fin 3 → A)
    (h : ∀ i, Realizes X r (t i)) :
    ∃ i j, i ≠ j ∧ (t i - t j = 0 ∨ t i - t j ∈ S) := by
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp (h 0).2
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp (h 1).2
  obtain ⟨z,hz,ez⟩ := List.mem_map.mp (h 2).2
  simp only [blocked,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨c,_,hc⟩ := ok x hx y hy z hz
  unfold bad3 at hc
  obtain ⟨u,hu,v,hv,e⟩ := check_sound (h 0).1 hc
  have a : dot X u = 0 ∨ dot X u ∈ S := by
    rw [e]
    rcases List.mem_cons.mp hv with rfl | hv
    · left; cases X <;> rfl
    · exact Or.inr ((m.gen _).mpr ⟨v,hv,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · rw [dot_diff,ex,ey] at a
    exact ⟨0,1,by decide,a⟩
  · rw [dot_diff,ex,ez] at a
    exact ⟨0,2,by decide,a⟩
  · rw [dot_diff,ey,ez] at a
    exact ⟨1,2,by decide,a⟩
theorem finish {S : Finset A} {X : List A} {steps : List Vec}
    (m : Model S X steps) (rs : List Row) (cs : List (List Incompat))
    (ok : uniqueRows steps rs cs = true)
    (lock : ∀ r ∈ rs, ∃ d, blocked steps r d = true)
    (arms : ∀ t, Nonempty (Arm S t) → ∃ r ∈ rs, Realizes X r t) :
    forbidden S := by
  intro t ht
  obtain ⟨r,hr,h⟩ := arms _ (ht 0)
  obtain ⟨d,hd⟩ := lock _ hr
  apply blocked_sound m r d hd t
  intro i
  obtain ⟨u,hu,g⟩ := arms _ (ht i)
  exact unique_sound m rs cs ok u hu r hr g.1 h.1 ▸ g
end CubicHost
