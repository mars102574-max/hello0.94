import Direct300.Schedule

namespace Direct300.S8992

def slice : Slice := ⟨30860344723, 30863623297, 104689567391, 104701211341, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204911 := by decide +kernel

def plan : Schedule 30860344723 30863623297 104689567391 104701211341 :=
  .leaf slice bounds.1

end Direct300.S8992
