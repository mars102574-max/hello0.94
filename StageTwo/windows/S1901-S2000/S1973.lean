import Direct300.Schedule

namespace Direct300.S1973

def slice : Slice := ⟨7260492464, 7263998669, 22958144576, 22969789586, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219138 := by decide +kernel

def plan : Schedule 7260492464 7263998669 22958144576 22969789586 :=
  .leaf slice bounds.1

end Direct300.S1973
