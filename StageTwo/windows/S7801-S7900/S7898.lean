import Direct300.Schedule

namespace Direct300.S7898

def slice : Slice := ⟨27263796987, 27267093867, 91951086741, 91962730691, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206055 := by decide +kernel

def plan : Schedule 27263796987 27267093867 91951086741 91962730691 :=
  .leaf slice bounds.1

end Direct300.S7898
