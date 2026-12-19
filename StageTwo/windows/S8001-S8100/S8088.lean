import Direct300.Schedule

namespace Direct300.S8088

def slice : Slice := ⟨27889884381, 27893177891, 94163437128, 94175081076, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205845 := by decide +kernel

def plan : Schedule 27889884381 27893177891 94163437128 94175081076 :=
  .leaf slice bounds.1

end Direct300.S8088
