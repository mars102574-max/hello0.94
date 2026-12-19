import Direct300.Schedule

namespace Direct300.S6907

def slice : Slice := ⟨23987329694, 23990645704, 80411932882, 80423576828, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207251 := by decide +kernel

def plan : Schedule 23987329694 23990645704 80411932882 80423576828 :=
  .leaf slice bounds.1

end Direct300.S6907
