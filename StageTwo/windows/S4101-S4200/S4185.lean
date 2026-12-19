import Direct300.Schedule

namespace Direct300.S4185

def slice : Slice := ⟨14870108500, 14873498273, 48716905434, 48728550444, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211861 := by decide +kernel

def plan : Schedule 14870108500 14873498273 48716905434 48728550444 :=
  .leaf slice bounds.1

end Direct300.S4185
