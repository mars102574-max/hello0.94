import Direct300.Schedule

namespace Direct300.S2022

def slice : Slice := ⟨7432201939, 7435704222, 23528750040, 23540395051, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218893 := by decide +kernel

def plan : Schedule 7432201939 7435704222 23528750040 23540395051 :=
  .leaf slice bounds.1

end Direct300.S2022
