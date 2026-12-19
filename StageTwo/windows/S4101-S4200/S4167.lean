import Direct300.Schedule

namespace Direct300.S4167

def slice : Slice := ⟨14809086463, 14812476881, 48507295263, 48518940271, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211902 := by decide +kernel

def plan : Schedule 14809086463 14812476881 48507295263 48518940271 :=
  .leaf slice bounds.1

end Direct300.S4167
