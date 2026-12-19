import Direct300.Schedule

namespace Direct300.S0474

def slice : Slice := ⟨1870749560, 1874495106, 5511664107, 5523296076, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234097 := by decide +kernel

def plan : Schedule 1870749560 1874495106 5511664107 5523296076 :=
  .leaf slice bounds.1

end Direct300.S0474
