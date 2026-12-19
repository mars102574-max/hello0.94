import Direct300.Schedule

namespace Direct300.S8002

def slice : Slice := ⟨27606576733, 27609871758, 93162057478, 93173701428, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205940 := by decide +kernel

def plan : Schedule 27606576733 27609871758 93162057478 93173701428 :=
  .leaf slice bounds.1

end Direct300.S8002
