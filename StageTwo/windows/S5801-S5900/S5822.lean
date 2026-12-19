import Direct300.Schedule

namespace Direct300.S5822

def slice : Slice := ⟨20376459170, 20379799882, 67778247775, 67789891725, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208795 := by decide +kernel

def plan : Schedule 20376459170 20379799882 67778247775 67789891725 :=
  .leaf slice bounds.1

end Direct300.S5822
