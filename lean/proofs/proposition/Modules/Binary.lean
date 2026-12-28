import Box
namespace CubicHost
variable {A : Type} [AddCommGroup A] {S : Finset A}
noncomputable def paired (S : Finset A) (b : A) := by classical exact S.filter (fun x => x - b ∈ S)
theorem paired_mem {b x : A} : x ∈ paired S b ↔ x ∈ S ∧ x-b ∈ S := by
  classical
  exact Finset.mem_filter

theorem arm_span (hz : 0 ∉ S) (hc : S.card = 6) (inv : ∀ x ∈ S, -x = x)
    {t : A} (a : Arm S t) :
    ∃ U : Finset A, U.card ≤ 8 ∧ 0 ∈ U ∧ (∀ x ∈ U, ∀ y ∈ U, x-y ∈ U) ∧
      (∀ x ∈ S, x ≠ t → x ∈ U) ∧ (∀ x ∈ S, x ≠ t → ∃ y ∈ S, y ≠ t ∧ x-y ∈ S ∧ x-y ≠ t) := by
  classical
  obtain ⟨b,c,d,s,⟨hb,hc',hd,hu,hv,hp,hq⟩,ht,miss⟩ := a
  have ncd := miss (c-d) (by simp)
  have ne : c ≠ d := sub_ne_zero.mp ncd.1
  have nb : b ≠ 0 := fun h => hz (h ▸ hb)
  have odd (x : A) : x - b - b = x := by
    rw [sub_eq_add_neg (x-b),inv b hb,sub_add_cancel]
  have nc : t ≠ c := by
    intro he
    apply (miss (t-s) (by simp)).2
    rw [he,← neg_sub s c,inv _ hp]; exact hp
  have nd : t ≠ d := by
    intro he
    apply (miss (t-s) (by simp)).2
    rw [he,← neg_sub s d,inv _ hq]; exact hq
  have nu : t ≠ c-b := by
    intro he
    apply (miss (t+b-s) (by simp)).2
    rw [he,sub_add_cancel,← neg_sub s c,inv _ hp]; exact hp
  have nv : t ≠ d-b := by
    intro he
    apply (miss (t+b-s) (by simp)).2
    rw [he,sub_add_cancel,← neg_sub s d,inv _ hq]; exact hq
  let P := ({c,d,c-b,d-b} : Finset A)
  have avoid : b ∉ P := by
    have bc : b ≠ c := fun e => hz (sub_eq_zero.mpr e.symm ▸ hu)
    have bd : b ≠ d := fun e => hz (sub_eq_zero.mpr e.symm ▸ hv)
    have aux (x : A) (hx : x ∈ S) (e : b = x-b) : False := by
      have h := odd x
      rw [← e,sub_self] at h
      exact hz (h.symm ▸ hx)
    simp [P,bc,bd,show b ≠ c-b from aux c hc',show b ≠ d-b from aux d hd]
  have dist : c ≠ d-b := by
    intro e
    apply ncd.2
    rw [e,sub_right_comm,sub_self,zero_sub,inv b hb]
    exact hb
  have dist' : d ≠ c-b := by
    intro e
    exact dist ((odd c).symm.trans (congrArg (· - b) e.symm))
  have cp : P.card = 4 := by
    have aux (x : A) : x ≠ x-b := by
      intro e
      exact nb (by simpa using (sub_eq_self.mp e.symm))
    simp [P,Finset.card_insert_of_notMem,ne,dist,dist',aux,sub_left_inj]
  have member (x : A) (hx : x ∈ P) : x ∈ paired S b := by
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [paired_mem]
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨hc',hu⟩
    · exact ⟨hd,hv⟩
    · rw [odd]; exact ⟨hu,hc'⟩
    · rw [odd]; exact ⟨hv,hd⟩
  have no (x : A) (hx : x ∈ S) (nx : x ∉ P) (xb : x ≠ b) :
      ∀ y ∈ S, y ≠ b → y ∉ P → y = x := by
    have full : insert x (insert b P) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz'
        simp only [Finset.mem_insert] at hz'
        rcases hz' with rfl|rfl|h
        · exact hx
        · exact hb
        · exact (paired_mem.mp (member _ h)).1
      · simp [Finset.card_insert_of_notMem,xb,nx,avoid,cp,hc]
    intro y hy yb ny
    rw [← full] at hy
    simpa [yb,ny] using hy
  have tb : t ≠ b := by
    intro e
    have outside (x : A) (hx : x ∈ S) (hm : t-x ∉ S) : x ∉ P := by
      intro h
      apply hm
      have f := (paired_mem.mp (member _ h)).2
      rw [e,← neg_sub x b,inv _ f]; exact f
    have op := outside (s-c) hp (by
      rw [show t-(s-c) = t+c-s by abel];exact (miss _ (by simp)).2)
    have oq := outside (s-d) hq (by
      rw [show t-(s-d) = t+d-s by abel];exact (miss _ (by simp)).2)
    have xb (x : A) (hx : x ∈ S) : s-x ≠ b := by
      intro eq
      apply (miss (s-b) (by simp)).2
      rw [← eq,sub_sub_cancel]; exact hx
    exact ne (sub_right_inj.mp (no _ hp op (xb c hc') _ hq (xb d hd) oq).symm)
  have allP (x : A) (hx : x ∈ S) (xt : x ≠ t) : x = b ∨ x ∈ P := by
    by_cases xb : x = b
    · exact Or.inl xb
    exact Or.inr (Classical.byContradiction fun h => xt (no t ht (by simp [P,nc,nd,nu,nv]) tb x hx xb h))
  obtain ⟨U,card,zero,B,C,D,closed⟩ := box b c d (inv b hb) (inv c hc') (inv d hd)
  refine ⟨U,card,zero,closed,?_,?_⟩
  · intro x hx xt
    rcases allP x hx xt with rfl | h
    · exact B
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact C
    · exact D
    · exact closed _ C _ B
    · exact closed _ D _ B
  · intro x hx xt
    rcases allP x hx xt with rfl | h
    · refine ⟨c,hc',Ne.symm nc,?_⟩
      rw [← neg_sub c _,inv _ hu]
      exact ⟨hu,Ne.symm nu⟩
    refine ⟨b,hb,Ne.symm tb,(paired_mem.mp (member x h)).2,?_⟩
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Ne.symm nu
    · exact Ne.symm nv
    · rw [odd]; exact Ne.symm nc
    · rw [odd]; exact Ne.symm nd

theorem binary_forbidden (hz : 0 ∉ S) (hc : S.card = 6) (inv : ∀ x ∈ S, -x = x)
    (big : large S) : forbidden S := by
  intro t ht
  obtain ⟨a⟩ := ht 0
  obtain ⟨b⟩ := ht 1
  by_cases eq : t 0 = t 1
  · exact ⟨0,1,by decide,Or.inl (sub_eq_zero.mpr eq)⟩
  obtain ⟨U,hU,z,sub,mem,_⟩ := arm_span hz hc inv a
  obtain ⟨_,_,_,_,_,seq⟩ := arm_span hz hc inv b
  obtain ⟨y,hy,_,hd,_⟩ := seq _ a.tip eq
  have ne : y ≠ t 0 := by
    intro he
    exact hz (sub_eq_zero.mpr he.symm ▸ hd)
  have diff : t 0-y ≠ t 0 := fun h => hz (sub_eq_self.mp h ▸ hy)
  have top : t 0 ∈ U := by
    have h := sub _ (mem _ hd diff) _ (mem _ hy ne)
    rwa [sub_eq_add_neg (t 0-y), inv y hy, sub_add_cancel] at h
  have lo := big U z (by
    intro u hu x hx
    have f : x ∈ U := by
      by_cases e : x = t 0
      · exact e.symm ▸ top
      exact mem x hx e
    have h := sub u hu x f
    rwa [sub_eq_add_neg,inv _ hx] at h)
  omega
end CubicHost
