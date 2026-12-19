import Direct300.Schedule

namespace Direct300.S9139

def slice : Slice := ⟨31342128557, 31345404856, 106401227954, 106412871903, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204769 := by decide +kernel

def plan : Schedule 31342128557 31345404856 106401227954 106412871903 :=
  .leaf slice bounds.1

end Direct300.S9139
