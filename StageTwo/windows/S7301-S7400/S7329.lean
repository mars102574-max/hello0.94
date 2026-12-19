import Direct300.Schedule

namespace Direct300.S7329

def slice : Slice := ⟨25384880187, 25388187709, 85325679530, 85337323479, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206721 := by decide +kernel

def plan : Schedule 25384880187 25388187709 85325679530 85337323479 :=
  .leaf slice bounds.1

end Direct300.S7329
