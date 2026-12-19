import Direct300.Schedule

namespace Direct300.S8001

def slice : Slice := ⟨27603281691, 27606576733, 93150413530, 93162057478, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205941 := by decide +kernel

def plan : Schedule 27603281691 27606576733 93150413530 93162057478 :=
  .leaf slice bounds.1

end Direct300.S8001
