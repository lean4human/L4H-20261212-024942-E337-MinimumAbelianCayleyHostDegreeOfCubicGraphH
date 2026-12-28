import Tips
import Rows1
namespace CubicHost.Case1
def locks : List (List Check) := [
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩],
[⟨0,0,[0,0,0,0,0]⟩]]
theorem locked : ∀ r ∈ rows, ∃ d, blocked steps r d = true := by
  have h : rows.all (fun r => locks.any (blocked steps r)) = true := by decide +kernel
  intro r hr
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp h r hr)
  exact ⟨d,hd⟩
end CubicHost.Case1
