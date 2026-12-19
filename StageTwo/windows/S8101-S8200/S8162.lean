import Direct300.Schedule

namespace Direct300.S8162

def slice : Slice := ⟨28133557020, 28136849241, 95025089385, 95036733333, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205764 := by decide +kernel

def plan : Schedule 28133557020 28136849241 95025089385 95036733333 :=
  .leaf slice bounds.1

end Direct300.S8162
