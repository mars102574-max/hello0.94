import Direct300.Schedule

namespace Direct300.S7059

def slice : Slice := ⟨24491126781, 24494439671, 82181813190, 82193457140, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207056 := by decide +kernel

def plan : Schedule 24491126781 24494439671 82181813190 82193457140 :=
  .leaf slice bounds.1

end Direct300.S7059
