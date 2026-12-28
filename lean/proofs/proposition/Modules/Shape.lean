import Target
namespace CubicHost
variable {A : Type} [AddCommGroup A]
theorem splitSigns (S : Finset A) (sym : ∀ x, x ∈ S ↔ -x ∈ S) :
    ∃ P I : List A, (∀ i ∈ I, -i = i) ∧
      (∀ x, x ∈ S ↔ x ∈ P ∨ -x ∈ P ∨ x ∈ I) ∧ 2*P.length + I.length = S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst S
      exact ⟨[],[],by simp⟩
    by_cases self : -x = x
    · have sub := Finset.erase_ssubset hx
      have sym' (y) : y ∈ S.erase x ↔ -y ∈ S.erase x := by
        rw [Finset.mem_erase,Finset.mem_erase,← sym, Ne, Ne,neg_eq_iff_eq_neg,self]
      obtain ⟨P,I,hi,mem,card⟩ := ih _ sub sym'
      refine ⟨P,x::I,by simp [self]; exact hi,?_,?_⟩
      · intro y
        specialize mem y
        rw [Finset.mem_erase] at mem
        rw [List.mem_cons]
        by_cases e : y = x
        · subst y; simp [hx]
        · tauto
      · rw [List.length_cons,← Nat.add_assoc,card,Finset.card_erase_add_one hx]
    · have hx' := (sym x).mp hx
      have hy : -x ∈ S.erase x := Finset.mem_erase.mpr ⟨self,hx'⟩
      have sub := lt_trans (Finset.erase_ssubset hy) (Finset.erase_ssubset hx)
      have sym' (y) : y ∈ (S.erase x).erase (-x) ↔ -y ∈ (S.erase x).erase (-x) := by
        simp only [Finset.mem_erase, Ne,neg_eq_iff_eq_neg,neg_neg,← sym y]
        tauto
      obtain ⟨P,I,hi,mem,card⟩ := ih _ sub sym'
      refine ⟨x::P,I,hi,?_,?_⟩
      · intro y
        specialize mem y
        simp only [Finset.mem_erase] at mem
        simp only [List.mem_cons,neg_eq_iff_eq_neg]
        by_cases e : y = x
        · subst y; simp [hx]
        by_cases e' : y = -x
        · subst y; simp [hx']
        tauto
      · rw [List.length_cons]
        have c := Finset.card_erase_add_one hx
        have d := Finset.card_erase_add_one hy
        omega
end CubicHost
