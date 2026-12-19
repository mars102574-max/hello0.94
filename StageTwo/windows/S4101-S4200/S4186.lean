import Direct300.Schedule

namespace Direct300.S4186

def slice : Slice := ⟨14873498273, 14876888009, 48728550444, 48740195450, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211859 := by decide +kernel

def plan : Schedule 14873498273 14876888009 48728550444 48740195450 :=
  .leaf slice bounds.1

end Direct300.S4186
