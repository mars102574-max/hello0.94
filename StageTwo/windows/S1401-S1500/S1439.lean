import Direct300.Schedule

namespace Direct300.S1439

def slice : Slice := ⟨5375256723, 5378814163, 16739709543, 16751354550, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222340 := by decide +kernel

def plan : Schedule 5375256723 5378814163 16739709543 16751354550 :=
  .leaf slice bounds.1

end Direct300.S1439
