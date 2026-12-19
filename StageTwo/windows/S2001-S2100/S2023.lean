import Direct300.Schedule

namespace Direct300.S2023

def slice : Slice := ⟨7435704222, 7439206425, 23540395051, 23552040057, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 218888 := by decide +kernel

def plan : Schedule 7435704222 7439206425 23540395051 23552040057 :=
  .leaf slice bounds.1

end Direct300.S2023
