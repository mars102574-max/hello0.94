import Direct300.Schedule

namespace Direct300.S7581

def slice : Slice := ⟨26217767147, 26221069849, 88259954780, 88271598728, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206419 := by decide +kernel

def plan : Schedule 26217767147 26221069849 88259954780 88271598728 :=
  .leaf slice bounds.1

end Direct300.S7581
