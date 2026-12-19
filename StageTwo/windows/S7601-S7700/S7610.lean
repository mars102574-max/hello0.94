import Direct300.Schedule

namespace Direct300.S7610

def slice : Slice := ⟨26313537895, 26316840054, 88597629313, 88609273264, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206385 := by decide +kernel

def plan : Schedule 26313537895 26316840054 88597629313 88609273264 :=
  .leaf slice bounds.1

end Direct300.S7610
