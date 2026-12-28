import Single
namespace CubicHost
inductive Tree where
  | fork (kids : List Tree)
  | clash (c : Check)
  | edge (c : Check)
  | done (i : ℕ) (cs : List Vec)
def branch (steps : List Vec) (test : Vec → Tree → Bool) (L : List Tree) : Bool :=
  match steps,L with
  | [],_ => true
  | x::xs,t::ts => test x t && branch xs test ts
  | _,_ => false
theorem branch_sound {steps : List Vec} {test : Vec → Tree → Bool} {L : List Tree}
    (ok : branch steps test L = true) : ∀ x ∈ steps, ∃ t, test x t = true := by
  induction steps generalizing L with
  | nil => simp
  | cons x xs ih =>
    cases L with
    | nil => simp [branch] at ok
    | cons t ts =>
      rw [branch,Bool.and_eq_true] at ok
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨t,ok.1⟩
      · exact ih ok.2 _ hy

def guardNode (steps H N : List Vec) (next : Vec → Tree → Bool) : Tree → Bool
  | .fork L => branch steps next L
  | .clash c => check H (differences ([]::steps)) [[]] c
  | .edge c => check H N ([]::steps) c
  | _ => false
variable {A : Type} [AddCommGroup A] {S : Finset A} {X : List A} {steps : List Vec}
def safe (S : Finset A) (X : List A) (N : List Vec) := ∀ w ∈ N, dot X w ≠ 0 ∧ dot X w ∉ S
theorem guard_sound {H N : List Vec} {next : Vec → Tree → Bool} {tree : Tree}
    (m : Model S X steps) (h : holds X H) (safeN : safe S X N)
    (ok : guardNode steps H N next tree = true) :
    ∀ x ∈ steps, ∃ t, next x t = true := by
  cases tree with
  | fork L => exact branch_sound ok
  | clash c => exact (clash_false m h (.clash c) ok).elim
  | edge c =>
    rw [guardNode] at ok
    obtain ⟨x,hx,y,hy,e⟩ := check_sound h ok
    have a := safeN x hx
    rcases List.mem_cons.mp hy with rfl|hy
    · have hz : dot X [] = 0 := by cases X <;> rfl
      exact (a.1 (e.trans hz)).elim
    · exact (a.2 ((m.gen _).mpr ⟨y,hy,e.symm⟩)).elim
  | done => simp [guardNode] at ok

def leaf (steps H : List Vec) (rs : List Row) (l : Label) : Tree → Bool
  | .done i cs => accept steps H rs l (.keep i cs)
  | .edge c => accept steps H rs l (.extra c)
  | _ => false
def walk (steps H : List Vec) (rs : List Row) : Tree → Bool :=
  guardNode steps H [] fun b =>
  guardNode steps H [] fun c =>
  guardNode steps H [] fun u =>
  let H₁ := difference (difference c b) u :: H
  guardNode steps H₁ [] fun d =>
  guardNode steps H₁ [difference c d] fun v =>
  let H₂ := difference (difference d b) v :: H₁
  guardNode steps H₂ [difference c d] fun p =>
  let s := sumV c p
  let N := [s,difference s b,difference c d]
  guardNode steps H₂ N fun q =>
  let H₃ := difference s (sumV d q) :: H₂
  guardNode steps H₃ N fun t =>
  leaf steps H₃ rs ⟨b,c,d,s,t⟩
end CubicHost
