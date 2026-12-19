import Direct300.Schedule

namespace Direct300.S8663

def slice : Slice := ⟨29780835225, 29784119038, 100858708037, 100870351986, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205239 := by decide +kernel

def plan : Schedule 29780835225 29784119038 100858708037 100870351986 :=
  .leaf slice bounds.1

end Direct300.S8663
