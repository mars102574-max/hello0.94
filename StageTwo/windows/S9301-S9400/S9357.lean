import Direct300.Schedule

namespace Direct300.S9357

def slice : Slice := ⟨32056002177, 32059275175, 108939608925, 108951252872, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204563 := by decide +kernel

def plan : Schedule 32056002177 32059275175 108939608925 108951252872 :=
  .leaf slice bounds.1

end Direct300.S9357
