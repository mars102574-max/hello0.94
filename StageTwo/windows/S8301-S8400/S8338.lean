import Direct300.Schedule

namespace Direct300.S8338

def slice : Slice := ⟨28712723046, 28716012251, 97074424479, 97086068428, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205576 := by decide +kernel

def plan : Schedule 28712723046 28716012251 97074424479 97086068428 :=
  .leaf slice bounds.1

end Direct300.S8338
