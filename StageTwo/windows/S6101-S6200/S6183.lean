import Direct300.Schedule

namespace Direct300.S6183

def slice : Slice := ⟨21580866416, 21584198391, 71981713511, 71993357459, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208249 := by decide +kernel

def plan : Schedule 21580866416 21584198391 71981713511 71993357459 :=
  .leaf slice bounds.1

end Direct300.S6183
