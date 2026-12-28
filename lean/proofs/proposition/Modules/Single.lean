import Table
namespace CubicHost
structure Label where
  b : Vec
  c : Vec
  d : Vec
  s : Vec
  t : Vec
def misses (l : Label) : List Vec :=
  [l.s,difference l.s l.b,difference l.c l.d,difference l.t l.s,
   difference (sumV l.t l.b) l.s,difference (sumV l.t l.c) l.s,
   difference (sumV l.t l.d) l.s]
inductive Verdict where
  | impossible (c : Incompat)
  | extra (c : Check)
  | keep (i : ℕ) (cs : List Vec)

def accept (steps H : List Vec) (rs : List Row) (l : Label) : Verdict → Bool
  | .impossible c => impossible steps H c
  | .extra c => check H (misses l) ([]::steps) c
  | .keep i cs =>
    match rs[i]? with
    | some r => imply H r.rel cs && r.tips.contains l.t
    | none => false
variable {A : Type} [AddCommGroup A]
theorem accept_sound {S : Finset A} {X : List A} {steps H : List Vec}
    (m : Model S X steps) (h : holds X H) (rs : List Row)
    (l : Label) (noneq : ∀ w ∈ misses l, dot X w ≠ 0 ∧ dot X w ∉ S)
    (v : Verdict) (ok : accept steps H rs l v = true) :
    ∃ r ∈ rs, Realizes X r (dot X l.t) := by
  cases v with
  | impossible c => exact (clash_false m h c ok).elim
  | extra c =>
    rw [accept] at ok
    obtain ⟨x,hx,y,hy,e⟩ := check_sound h ok
    have a := noneq x hx
    rcases List.mem_cons.mp hy with rfl|hy
    · have hz : dot X [] = 0 := by cases X <;> rfl
      exact (a.1 (e.trans hz)).elim
    · exact (a.2 ((m.gen _).mpr ⟨y,hy,e.symm⟩)).elim
  | keep i cs =>
    rw [accept] at ok
    split at ok
    next r hr =>
      rw [Bool.and_eq_true,List.contains_iff_mem] at ok
      exact ⟨r,List.mem_of_getElem? hr,imply_sound h _ _ ok.1,List.mem_map.mpr ⟨_,ok.2,rfl⟩⟩
    next => contradiction
end CubicHost
