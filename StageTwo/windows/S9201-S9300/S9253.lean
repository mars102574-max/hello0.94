import Direct300.Schedule

namespace Direct300.S9253

def slice : Slice := ⟨31715528358, 31718802921, 107728638188, 107740282136, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204661 := by decide +kernel

def plan : Schedule 31715528358 31718802921 107728638188 107740282136 :=
  .leaf slice bounds.1

end Direct300.S9253
