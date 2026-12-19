import Direct300.Schedule

namespace Direct300.S1527

def slice : Slice := ⟨5687882837, 5691430530, 17764470373, 17776115384, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221731 := by decide +kernel

def plan : Schedule 5687882837 5691430530 17764470373 17776115384 :=
  .leaf slice bounds.1

end Direct300.S1527
