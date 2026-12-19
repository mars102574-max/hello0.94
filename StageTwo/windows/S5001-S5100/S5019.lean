import Direct300.Schedule

namespace Direct300.S5019

def slice : Slice := ⟨17685360160, 17688722618, 58428156401, 58439800353, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210154 := by decide +kernel

def plan : Schedule 17685360160 17688722618 58428156401 58439800353 :=
  .leaf slice bounds.1

end Direct300.S5019
