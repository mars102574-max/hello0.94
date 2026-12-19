import Direct300.Schedule

namespace Direct300.S6736

def slice : Slice := ⟨23419983542, 23423303154, 78420817530, 78432461479, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207476 := by decide +kernel

def plan : Schedule 23419983542 23423303154 78420817530 78432461479 :=
  .leaf slice bounds.1

end Direct300.S6736
