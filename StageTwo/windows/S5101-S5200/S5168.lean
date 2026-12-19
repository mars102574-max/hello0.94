import Direct300.Schedule

namespace Direct300.S5168

def slice : Slice := ⟨18186045801, 18189403950, 60163104862, 60174748811, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209885 := by decide +kernel

def plan : Schedule 18186045801 18189403950 60163104862 60174748811 :=
  .leaf slice bounds.1

end Direct300.S5168
