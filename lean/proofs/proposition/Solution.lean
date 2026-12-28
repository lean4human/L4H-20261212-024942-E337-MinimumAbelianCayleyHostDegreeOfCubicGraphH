import Target
import Upper
import Case0
import Case1
import Case2
import Case3
open CubicHost
theorem wishpool_solution : wishpool_target_prop := by
  refine enough (reduceSix ?_) upper
  intro A inst S hz sym hc big
  obtain ⟨P,I,inv,mem,sz⟩ := splitSigns S sym
  have bound : P.length ≤ 3 := by omega
  have split : P.length = 0 ∨ P.length = 1 ∨ P.length = 2 ∨ P.length = 3 := by omega
  rcases split with h|h|h|h
  · exact Case0.reject S hz hc big P I h (by omega) inv mem
  · exact Case1.reject S hz hc big P I h (by omega) inv mem
  · exact Case2.reject S hz hc big P I h (by omega) inv mem
  · exact Case3.reject S hz hc big P I h (by omega) inv mem
