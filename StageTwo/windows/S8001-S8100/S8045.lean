import Direct300.Schedule

namespace Direct300.S8045

def slice : Slice := ⟨27748246838, 27751541103, 93662747304, 93674391252, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205892 := by decide +kernel

def plan : Schedule 27748246838 27751541103 93662747304 93674391252 :=
  .leaf slice bounds.1

end Direct300.S8045
