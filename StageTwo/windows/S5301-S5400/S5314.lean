import Direct300.Schedule

namespace Direct300.S5314

def slice : Slice := ⟨18676037340, 18679391397, 61863121475, 61874765427, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209629 := by decide +kernel

def plan : Schedule 18676037340 18679391397 61863121475 61874765427 :=
  .leaf slice bounds.1

end Direct300.S5314
