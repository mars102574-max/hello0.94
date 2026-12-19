import Direct300.Schedule

namespace Direct300.S2697

def slice : Slice := ⟨9780137340, 9783594206, 31389131404, 31400776412, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216055 := by decide +kernel

def plan : Schedule 9780137340 9783594206 31389131404 31400776412 :=
  .leaf slice bounds.1

end Direct300.S2697
