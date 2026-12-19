import Direct300.Schedule

namespace Direct300.S1192

def slice : Slice := ⟨4492830742, 4496415441, 13863418293, 13875050262, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224044 := by decide +kernel

def plan : Schedule 4492830742 4496415441 13863418293 13875050262 :=
  .leaf slice bounds.1

end Direct300.S1192
