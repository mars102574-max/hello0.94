import Direct300.Schedule

namespace Direct300.S7464

def slice : Slice := ⟨25831220621, 25834525539, 86897612699, 86909256647, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206558 := by decide +kernel

def plan : Schedule 25831220621 25834525539 86897612699 86909256647 :=
  .leaf slice bounds.1

end Direct300.S7464
