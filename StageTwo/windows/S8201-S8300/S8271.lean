import Direct300.Schedule

namespace Direct300.S8271

def slice : Slice := ⟨28492307587, 28495597932, 96294279868, 96305923817, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205647 := by decide +kernel

def plan : Schedule 28492307587 28495597932 96294279868 96305923817 :=
  .leaf slice bounds.1

end Direct300.S8271
