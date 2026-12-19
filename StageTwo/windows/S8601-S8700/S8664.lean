import Direct300.Schedule

namespace Direct300.S8664

def slice : Slice := ⟨29784119038, 29787402835, 100870351986, 100881995935, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205238 := by decide +kernel

def plan : Schedule 29784119038 29787402835 100870351986 100881995935 :=
  .leaf slice bounds.1

end Direct300.S8664
