import Direct300.Schedule

namespace Direct300.S5149

def slice : Slice := ⟨18122235554, 18125594244, 59941869826, 59953513772, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209919 := by decide +kernel

def plan : Schedule 18122235554 18125594244 59941869826 59953513772 :=
  .leaf slice bounds.1

end Direct300.S5149
