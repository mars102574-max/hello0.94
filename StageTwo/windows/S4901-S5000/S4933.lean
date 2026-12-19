import Direct300.Schedule

namespace Direct300.S4933

def slice : Slice := ⟨17396078224, 17399443231, 57426776754, 57438420701, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210313 := by decide +kernel

def plan : Schedule 17396078224 17399443231 57426776754 57438420701 :=
  .leaf slice bounds.1

end Direct300.S4933
