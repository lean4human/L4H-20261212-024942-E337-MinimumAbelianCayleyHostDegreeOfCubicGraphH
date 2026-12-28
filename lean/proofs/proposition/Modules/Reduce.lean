import Linear
namespace CubicHost
variable {A : Type} [AddCommGroup A]
structure Check where
  i : ℕ
  j : ℕ
  a : Vec
def check (H left right : List Vec) (c : Check) : Bool :=
  match left[c.i]?,right[c.j]? with
  | some x,some y => reduces H x (axpy 0 x y) c.a
  | _,_ => false

theorem check_sound {X : List A} {H left right : List Vec} {c : Check}
    (h : holds X H) (hc : check H left right c = true) :
    ∃ x ∈ left, ∃ y ∈ right, dot X x = dot X y := by
  unfold check at hc
  split at hc
  next x y hx hy =>
    have he := dot_reduce h hc
    rw [dot_axpy,zero_smul,zero_add] at he
    exact ⟨x,List.mem_of_getElem? hx,y,List.mem_of_getElem? hy,he⟩
  next => contradiction

def imply (H G : List Vec) (cert : List Vec) : Bool :=
  match G,cert with
  | [],_ => true
  | v::vs,a::as' => (lin a H == v) && imply H vs as'
  | _,_ => false
theorem imply_sound {X : List A} {H : List Vec} (h : holds X H)
    (G cert : List Vec) (hc : imply H G cert = true) : holds X G := by
  induction G generalizing cert with
  | nil => simp [holds]
  | cons v vs ih =>
    cases cert with
    | nil => simp [imply] at hc
    | cons c cs =>
      rw [imply,Bool.and_eq_true] at hc
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · rw [← eq_of_beq hc.1,dot_lin _ _ _ h]
      · exact ih cs hc.2 w hm

def difference (v w : Vec) := axpy (-1) w v
theorem dot_diff (X : List A) (v w : Vec) : dot X (difference v w) = dot X v - dot X w := by
  rw [difference,dot_axpy,neg_one_smul,add_comm,sub_eq_add_neg]
def sumV (v w : Vec) := axpy 1 v w
theorem dot_sum (X : List A) (v w : Vec) : dot X (sumV v w) = dot X v + dot X w := by
  rw [sumV,dot_axpy,one_smul]
def differences (L : List Vec) : List Vec :=
  match L with
  | [] => []
  | x::xs => xs.map (difference x) ++ differences xs

theorem no_zero {X : List A} (L : List Vec) (nd : (L.map (dot X)).Nodup) :
    ∀ v ∈ differences L, dot X v ≠ 0 := by
  induction L with
  | nil => simp [differences]
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    intro v hv
    rw [differences,List.mem_append] at hv
    rcases hv with hm|hm
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      rw [dot_diff,sub_ne_zero]
      exact fun e => nd.1 (List.mem_map.mpr ⟨y,hy,e.symm⟩)
    · exact ih nd.2 v hm
end CubicHost
