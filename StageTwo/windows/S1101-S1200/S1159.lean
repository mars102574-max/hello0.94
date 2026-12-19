import Direct300.Schedule

namespace Direct300.S1159

def slice : Slice := ⟨4374456180, 4378045578, 13479563297, 13491195266, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224338 := by decide +kernel

def plan : Schedule 4374456180 4378045578 13479563297 13491195266 :=
  .leaf slice bounds.1

end Direct300.S1159
