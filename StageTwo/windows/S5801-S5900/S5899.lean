import Direct300.Schedule

namespace Direct300.S5899

def slice : Slice := ⟨20633621155, 20636959955, 68674831878, 68686475827, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208675 := by decide +kernel

def plan : Schedule 20633621155 20636959955 68674831878 68686475827 :=
  .leaf slice bounds.1

end Direct300.S5899
