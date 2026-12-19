import Direct300.Schedule

namespace Direct300.S0558

def slice : Slice := ⟨2184115810, 2187831890, 6488749555, 6500381524, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232255 := by decide +kernel

def plan : Schedule 2184115810 2187831890 6488749555 6500381524 :=
  .leaf slice bounds.1

end Direct300.S0558
