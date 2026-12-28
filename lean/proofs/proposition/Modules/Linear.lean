import Mathlib
namespace CubicHost
abbrev Vec := List ℤ
def dot {A : Type} [AddCommGroup A] (X : List A) (v : Vec) : A :=
  match X,v with
  | x::xs,n::ns => n • x + dot xs ns
  | _,_ => 0
def axpy (a : ℤ) (v w : Vec) : Vec :=
  match v,w with
  | x::xs,y::ys => (a*x+y)::axpy a xs ys
  | [],_ => w
  | _,[] => v.map (a*·)
def lin (a : List ℤ) (H : List Vec) : Vec :=
  match a,H with
  | x::xs,v::vs => axpy x v (lin xs vs)
  | _,_ => []
variable {A : Type} [AddCommGroup A]
theorem dot_axpy (X : List A) (a : ℤ) (v w : Vec) :
    dot X (axpy a v w) = a • dot X v + dot X w := by
  induction X generalizing v w with
  | nil => simp [dot]
  | cons x xs ih =>
    cases v with
    | nil => simp [axpy,dot]
    | cons n ns =>
      cases w with
      | nil =>
        have aux : axpy a ns [] = ns.map (a*·) := by cases ns <;> rfl
        have hh := ih ns []
        rw [aux] at hh
        simp [axpy,dot,hh,smul_add,mul_smul] at *
      | cons m ms =>
        rw [axpy,dot,ih,dot,dot,add_smul,mul_smul,smul_add]
        abel

def holds (X : List A) (H : List Vec) : Prop := ∀ v ∈ H, dot X v = 0

theorem dot_lin (X : List A) (H : List Vec) (a : Vec) (h : holds X H) :
    dot X (lin a H) = 0 := by
  induction a generalizing H with
  | nil => cases X <;> simp [lin,dot]
  | cons x xs ih =>
    cases H with
    | nil => cases X <;> simp [lin,dot]
    | cons v vs =>
      rw [lin,dot_axpy,h v (by simp),ih vs (fun w hw => h w (by simp [hw]))]
      simp
def reduces (H : List Vec) (v w : Vec) (a : Vec) : Bool :=
  axpy 1 v (lin a H) == w
theorem dot_reduce {X : List A} {H : List Vec} {v w a : Vec}
    (h : holds X H) (hc : reduces H v w a = true) : dot X v = dot X w := by
  unfold reduces at hc
  rw [← eq_of_beq hc,dot_axpy,dot_lin _ _ _ h,one_smul,add_zero]
end CubicHost
