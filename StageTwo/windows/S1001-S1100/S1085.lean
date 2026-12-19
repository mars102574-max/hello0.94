import Direct300.Schedule

namespace Direct300.S1085

def slice : Slice := ⟨4108429786, 4112030274, 12618797543, 12630429515, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225031 := by decide +kernel

def plan : Schedule 4108429786 4112030274 12618797543 12630429515 :=
  .leaf slice bounds.1

end Direct300.S1085
