import Direct300.Schedule

namespace Direct300.S9258

def slice : Slice := ⟨31731901021, 31735175508, 107786857934, 107798501882, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204656 := by decide +kernel

def plan : Schedule 31731901021 31735175508 107786857934 107798501882 :=
  .leaf slice bounds.1

end Direct300.S9258
