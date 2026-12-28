import Branches
namespace CubicHost
variable {A : Type} [AddCommGroup A] {S : Finset A} {X : List A} {steps : List Vec}
theorem consHold {H : List Vec} {w : Vec} (h : holds X H) (e : dot X w = 0) :
    holds X (w::H) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact e
  · exact h _ hv
theorem walk_sound {H : List Vec} {rs : List Row} {tree : Tree}
    (m : Model S X steps) (h : holds X H) (ok : walk steps H rs tree = true) :
    ∀ t, Nonempty (Arm S t) → ∃ r ∈ rs, Realizes X r t := by
  rintro t ⟨⟨B,C,D,F,⟨hb,hc,hd,hu,hv,hp,hq⟩,ht,miss⟩⟩
  obtain ⟨b,mb,eb⟩ := (m.gen _).mp hb
  obtain ⟨c,mc,ec⟩ := (m.gen _).mp hc
  obtain ⟨d,md,ed⟩ := (m.gen _).mp hd
  obtain ⟨u,mu,eu⟩ := (m.gen _).mp hu
  obtain ⟨v,mv,ev⟩ := (m.gen _).mp hv
  obtain ⟨p,mp,ep⟩ := (m.gen _).mp hp
  obtain ⟨q,mq,eq⟩ := (m.gen _).mp hq
  obtain ⟨w,mw,ew⟩ := (m.gen _).mp ht
  have nil : safe S X [] := by simp [safe]
  unfold walk at ok
  obtain ⟨l1,e1⟩ := guard_sound m h nil ok b mb
  obtain ⟨l2,e2⟩ := guard_sound m h nil e1 c mc
  obtain ⟨l3,e3⟩ := guard_sound m h nil e2 u mu
  have h1 := consHold (w := difference (difference c b) u) h (by simp [dot_diff,ec,eb,eu])
  obtain ⟨l4,e4⟩ := guard_sound m h1 nil e3 d md
  have cut : safe S X [difference c d] := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst z
    rw [dot_diff,ec,ed]
    exact miss _ (by simp)
  obtain ⟨l5,e5⟩ := guard_sound m h1 cut e4 v mv
  have h2 := consHold (w := difference (difference d b) v) h1 (by simp [dot_diff,ed,eb,ev])
  obtain ⟨l6,e6⟩ := guard_sound m h2 cut e5 p mp
  let s := sumV c p
  have es : dot X s = F := by rw [show s = sumV c p from rfl,dot_sum,ec,ep]; abel
  have more : safe S X [s,difference s b,difference c d] := by
    intro z hz
    apply miss
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (show dot X z = F ∨ dot X z = F-B ∨ dot X z = C-D ∨ dot X z = t-F ∨
         dot X z = t+B-F ∨ dot X z = t+C-F ∨ dot X z = t+D-F from by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl <;> simp [dot_diff,es,eb,ec,ed])
  obtain ⟨l7,e7⟩ := guard_sound m h2 more e6 q mq
  have h3 := consHold (w := difference s (sumV d q)) h2 (by rw [dot_diff,es,dot_sum,ed,eq]; abel)
  obtain ⟨l8,e8⟩ := guard_sound m h3 more e7 w mw
  let l : Label := ⟨b,c,d,s,w⟩
  have last : safe S X (misses l) := by
    intro z hz
    apply miss
    simp only [l,misses,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dot_diff,dot_sum,eb,ec,ed,ew,es]
  rw [← ew]
  change leaf steps _ rs l l8 = true at e8
  cases l8 with
  | fork | clash => simp [leaf] at e8
  | edge a => exact accept_sound m h3 rs l last (.extra a) e8
  | done i cs => exact accept_sound m h3 rs l last (.keep i cs) e8
end CubicHost
