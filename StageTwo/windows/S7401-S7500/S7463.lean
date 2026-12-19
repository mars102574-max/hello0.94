import Direct300.Schedule

namespace Direct300.S7463

def slice : Slice := ⟨25827915684, 25831220621, 86885968750, 86897612699, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206559 := by decide +kernel

def plan : Schedule 25827915684 25831220621 86885968750 86897612699 :=
  .leaf slice bounds.1

end Direct300.S7463
