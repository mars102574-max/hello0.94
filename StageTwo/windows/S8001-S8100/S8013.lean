import Direct300.Schedule

namespace Direct300.S8013

def slice : Slice := ⟨27642821033, 27646115863, 93290140923, 93301784872, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205927 := by decide +kernel

def plan : Schedule 27642821033 27646115863 93290140923 93301784872 :=
  .leaf slice bounds.1

end Direct300.S8013
