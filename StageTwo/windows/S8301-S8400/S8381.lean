import Direct300.Schedule

namespace Direct300.S8381

def slice : Slice := ⟨28854143608, 28857432087, 97575114305, 97586758254, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205530 := by decide +kernel

def plan : Schedule 28854143608 28857432087 97575114305 97586758254 :=
  .leaf slice bounds.1

end Direct300.S8381
