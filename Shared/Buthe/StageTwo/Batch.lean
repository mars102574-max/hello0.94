import Buthe.StageTwo.Counts
import Buthe.StageTwo.Ordinate

namespace Buthe.StageTwo

theorem certify_window_from_prefixes {Point : Type u}
    (ordinate : Point → Ordinate) (onLine : Point → Prop)
    (leftClosed rightClosed : Point → Bool) (zeros : List Point)
    (boxes : List Bracket) (left right leftLower : Nat)
    (nested : ∀ z ∈ zeros, leftClosed z = true → rightClosed z = true)
    (geometry : checkBrackets left right boxes = true)
    (leftCount : leftLower ≤ (zeros.filter leftClosed).length)
    (rightCount : (zeros.filter rightClosed).length ≤ leftLower + boxes.length)
    (witness : ∀ b ∈ boxes, ∃ z, z ∈ inWindow leftClosed rightClosed zeros ∧
      Ordinate.inside b (ordinate z) ∧ onLine z) :
    Isolated (fun b z => Ordinate.inside b (ordinate z)) onLine boxes
      (inWindow leftClosed rightClosed zeros) :=
  isolate_ordinates ordinate onLine geometry witness
    (window_upper_of_prefix_bounds leftClosed rightClosed zeros leftLower boxes.length
      nested leftCount rightCount)

end Buthe.StageTwo
