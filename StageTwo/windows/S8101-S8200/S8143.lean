import Direct300.Schedule

namespace Direct300.S8143

def slice : Slice := ⟨28071001519, 28074294070, 94803854345, 94815498294, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205785 := by decide +kernel

def plan : Schedule 28071001519 28074294070 94803854345 94815498294 :=
  .leaf slice bounds.1

end Direct300.S8143
