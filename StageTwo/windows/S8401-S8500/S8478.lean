import Direct300.Schedule

namespace Direct300.S8478

def slice : Slice := ⟨29173047963, 29176334818, 98704577395, 98716221344, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205429 := by decide +kernel

def plan : Schedule 29173047963 29176334818 98704577395 98716221344 :=
  .leaf slice bounds.1

end Direct300.S8478
