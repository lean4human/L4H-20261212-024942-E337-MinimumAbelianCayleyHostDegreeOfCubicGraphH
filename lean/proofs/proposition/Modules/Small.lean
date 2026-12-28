import Large
import Reduce
namespace CubicHost
structure SmallCert where
  points : List Vec
  reductions : List (List Check)

def covers (H P steps : List Vec) (c : List Check) (v : Vec) : Bool :=
  match steps,c with
  | [],_ => true
  | w::ws,r::rs => check H [sumV v w] P r && covers H P ws rs v
  | _,_ => false

def closedCert (H P steps vs : List Vec) (cs : List (List Check)) : Bool :=
  match vs,cs with
  | [],_ => true
  | v::rest,c::rs => covers H P steps c v && closedCert H P steps rest rs
  | _,_ => false

def small (H steps : List Vec) (c : SmallCert) : Bool :=
  let P := [] :: c.points
  decide (P.length < 16) && closedCert H P steps P c.reductions
variable {A : Type} [AddCommGroup A] {X : List A} {H : List Vec}
theorem covers_sound (h : holds X H) (P steps : List Vec) (c : List Check)
    (v : Vec) (hc : covers H P steps c v = true) :
    ∀ w ∈ steps, ∃ y ∈ P, dot X v + dot X w = dot X y := by
  induction steps generalizing c with
  | nil => simp
  | cons w ws ih =>
    cases c with
    | nil => simp [covers] at hc
    | cons r rs =>
      rw [covers,Bool.and_eq_true] at hc
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · obtain ⟨x,hx,y,hy,he⟩ := check_sound h hc.1
        rw [List.mem_singleton] at hx
        subst x
        rw [dot_sum] at he
        exact ⟨y,hy,he⟩
      · exact ih rs hc.2 _ hm
theorem closed_sound (h : holds X H) (P steps vs : List Vec) (cs : List (List Check))
    (hc : closedCert H P steps vs cs = true) :
    ∀ v ∈ vs, ∀ w ∈ steps, ∃ y ∈ P, dot X v + dot X w = dot X y := by
  induction vs generalizing cs with
  | nil => simp
  | cons v vs ih =>
    cases cs with
    | nil => simp [closedCert] at hc
    | cons c rs =>
      rw [closedCert,Bool.and_eq_true] at hc
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact covers_sound h P steps c _ hc.1
      · exact ih rs hc.2 _ hm
theorem rejectSmall (S : Finset A) (big : large S) (h : holds X H) (steps : List Vec)
    (gen : ∀ s ∈ S, ∃ w ∈ steps, dot X w = s) (c : SmallCert)
    (hc : small H steps c = true) : False := by
  classical
  let P : List Vec := [] :: c.points
  let U := (P.map (dot X)).toFinset
  change (decide (P.length < 16) && closedCert H P steps P c.reductions) = true at hc
  rw [Bool.and_eq_true,decide_eq_true_eq] at hc
  have zero : (0:A) ∈ U := by
    have hz : dot X [] = 0 := by cases X <;> rfl
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨[],by simp [P],hz⟩)
  have lo := big U zero (by
    intro u hu s hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨w,hw,rfl⟩ := gen _ hs
    obtain ⟨y,hy,he⟩ := closed_sound h P steps P _ hc.2 v hv w hw
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,he.symm⟩))
  have hi : U.card ≤ P.length := by
    simpa using List.toFinset_card_le (P.map (dot X))
  exact (not_lt_of_ge (lo.trans hi)) hc.1
end CubicHost
