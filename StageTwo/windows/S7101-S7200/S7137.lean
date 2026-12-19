import Direct300.Schedule

namespace Direct300.S7137

def slice : Slice := ⟨24749471508, 24752782824, 83090041245, 83101685191, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206958 := by decide +kernel

def plan : Schedule 24749471508 24752782824 83090041245 83101685191 :=
  .leaf slice bounds.1

end Direct300.S7137
