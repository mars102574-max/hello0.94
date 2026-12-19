import Direct300.Schedule

namespace Direct300.S1084

def slice : Slice := ⟨4104829143, 4108429786, 12607165574, 12618797543, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225041 := by decide +kernel

def plan : Schedule 4104829143 4108429786 12607165574 12618797543 :=
  .leaf slice bounds.1

end Direct300.S1084
