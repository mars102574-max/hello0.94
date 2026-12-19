import Direct300.Schedule

namespace Direct300.S8366

def slice : Slice := ⟨28804814400, 28808103132, 97400455061, 97412099012, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205546 := by decide +kernel

def plan : Schedule 28804814400 28808103132 97400455061 97412099012 :=
  .leaf slice bounds.1

end Direct300.S8366
