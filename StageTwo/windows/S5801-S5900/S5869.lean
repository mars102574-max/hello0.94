import Direct300.Schedule

namespace Direct300.S5869

def slice : Slice := ⟨20533445671, 20536785213, 68325513396, 68337157346, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208722 := by decide +kernel

def plan : Schedule 20533445671 20536785213 68325513396 68337157346 :=
  .leaf slice bounds.1

end Direct300.S5869
