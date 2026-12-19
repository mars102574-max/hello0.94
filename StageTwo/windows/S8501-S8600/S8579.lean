import Direct300.Schedule

namespace Direct300.S8579

def slice : Slice := ⟨29504936681, 29508221867, 99880616285, 99892260235, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205325 := by decide +kernel

def plan : Schedule 29504936681 29508221867 99880616285 99892260235 :=
  .leaf slice bounds.1

end Direct300.S8579
