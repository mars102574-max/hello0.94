import Direct300.Schedule

namespace Direct300.S8026

def slice : Slice := ⟨27685652446, 27688947046, 93441512265, 93453156213, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205913 := by decide +kernel

def plan : Schedule 27685652446 27688947046 93441512265 93453156213 :=
  .leaf slice bounds.1

end Direct300.S8026
