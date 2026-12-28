import Small
namespace CubicHost
structure Row where
  rel : List Vec
  tips : List Vec
deriving DecidableEq
variable {A : Type} [AddCommGroup A]
def Realizes (X : List A) (r : Row) (t : A) : Prop :=
  holds X r.rel ∧ t ∈ r.tips.map (dot X)
inductive Incompat where
  | clash (c : Check)
  | few (c : SmallCert)
def impossible (steps H : List Vec) : Incompat → Bool
  | .clash c => check H (differences ([]::steps)) [[]] c
  | .few c => small H steps c
structure Model (S : Finset A) (X : List A) (steps : List Vec) : Prop where
  big : large S
  gen : ∀ s, s ∈ S ↔ ∃ v ∈ steps, dot X v = s
  diff : (([]::steps).map (dot X)).Nodup
theorem clash_false {S : Finset A} {X : List A} {steps H : List Vec}
    (m : Model S X steps) (h : holds X H) (c : Incompat)
    (ok : impossible steps H c = true) : False := by
  cases c with
  | few c => exact rejectSmall S m.big h steps (fun s hs => (m.gen s).mp hs) c ok
  | clash c =>
    obtain ⟨x,hx,y,hy,e⟩ := check_sound h (show check H (differences ([]::steps)) [[]] c = true from ok)
    have hy' := List.mem_singleton.mp hy
    subst y
    have hz : dot X [] = 0 := by cases X <;> rfl
    exact no_zero _ m.diff _ hx (e.trans hz)

def excludes (steps : List Vec) (r : Row) (rs : List Row) (cs : List Incompat) : Bool :=
  match rs,cs with
  | [],_ => true
  | y::ys,c::tail => impossible steps (r.rel ++ y.rel) c && excludes steps r ys tail
  | _,_ => false

theorem excludes_sound {S : Finset A} {X : List A} {steps : List Vec}
    (m : Model S X steps) (r : Row) (rs : List Row) (cs : List Incompat)
    (ok : excludes steps r rs cs = true) (hr : holds X r.rel) :
    ∀ y ∈ rs, ¬ holds X y.rel := by
  induction rs generalizing cs with
  | nil => simp
  | cons y ys ih =>
    cases cs with
    | nil => simp [excludes] at ok
    | cons c tail =>
      rw [excludes,Bool.and_eq_true] at ok
      intro z hz h
      rcases List.mem_cons.mp hz with rfl|hz
      · apply clash_false m _ c ok.1
        intro v hv
        exact (List.mem_append.mp hv).elim (hr v) (h v)
      · exact ih tail ok.2 z hz h
def uniqueRows (steps : List Vec) (rs : List Row) (cs : List (List Incompat)) : Bool :=
  match rs,cs with
  | [],_ => true
  | r::rest,c::tail => excludes steps r rest c && uniqueRows steps rest tail
  | _,_ => false
theorem unique_sound {S : Finset A} {X : List A} {steps : List Vec}
    (m : Model S X steps) (rs : List Row) (cs : List (List Incompat))
    (ok : uniqueRows steps rs cs = true) :
    ∀ u ∈ rs, ∀ v ∈ rs, holds X u.rel → holds X v.rel → u = v := by
  induction rs generalizing cs with
  | nil => simp
  | cons r rest ih =>
    cases cs with
    | nil => simp [uniqueRows] at ok
    | cons c tail =>
      rw [uniqueRows,Bool.and_eq_true] at ok
      intro u hu v hv h g
      rcases List.mem_cons.mp hu with rfl|hu <;> rcases List.mem_cons.mp hv with e|hv
      · exact e.symm
      · exact (excludes_sound m _ _ _ ok.1 h v hv g).elim
      · subst v
        exact (excludes_sound m _ _ _ ok.1 g u hu h).elim
      · exact ih tail ok.2 _ hu _ hv h g
end CubicHost
