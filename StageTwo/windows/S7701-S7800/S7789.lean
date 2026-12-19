import Direct300.Schedule

namespace Direct300.S7789

def slice : Slice := ⟨26904328834, 26907627687, 90681896255, 90693540205, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206179 := by decide +kernel

def plan : Schedule 26904328834 26907627687 90681896255 90693540205 :=
  .leaf slice bounds.1

end Direct300.S7789
