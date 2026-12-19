import Direct300.Schedule

namespace Direct300.S7420

def slice : Slice := ⟨25685785277, 25689091038, 86385278923, 86396922873, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206611 := by decide +kernel

def plan : Schedule 25685785277 25689091038 86385278923 86396922873 :=
  .leaf slice bounds.1

end Direct300.S7420
