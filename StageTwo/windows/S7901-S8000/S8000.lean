import Direct300.Schedule

namespace Direct300.S8000

def slice : Slice := ⟨27599986631, 27603281691, 93138769582, 93150413530, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205942 := by decide +kernel

def plan : Schedule 27599986631 27603281691 93138769582 93150413530 :=
  .leaf slice bounds.1

end Direct300.S8000
