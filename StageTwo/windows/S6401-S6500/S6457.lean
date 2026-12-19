import Direct300.Schedule

namespace Direct300.S6457

def slice : Slice := ⟨22492965148, 22496290854, 75172155646, 75183799596, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207857 := by decide +kernel

def plan : Schedule 22492965148 22496290854 75172155646 75183799596 :=
  .leaf slice bounds.1

end Direct300.S6457
