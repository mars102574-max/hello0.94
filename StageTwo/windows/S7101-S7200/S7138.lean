import Direct300.Schedule

namespace Direct300.S7138

def slice : Slice := ⟨24752782824, 24756094121, 83101685191, 83113329142, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206957 := by decide +kernel

def plan : Schedule 24752782824 24756094121 83101685191 83113329142 :=
  .leaf slice bounds.1

end Direct300.S7138
