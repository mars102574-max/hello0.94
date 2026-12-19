import Direct300.Schedule

namespace Direct300.S6908

def slice : Slice := ⟨23990645704, 23993961694, 80423576828, 80435220778, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207250 := by decide +kernel

def plan : Schedule 23990645704 23993961694 80423576828 80435220778 :=
  .leaf slice bounds.1

end Direct300.S6908
