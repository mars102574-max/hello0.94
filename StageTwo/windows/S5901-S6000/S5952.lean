import Direct300.Schedule

namespace Direct300.S5952

def slice : Slice := ⟨20810543689, 20813881189, 69291961196, 69303605147, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208594 := by decide +kernel

def plan : Schedule 20810543689 20813881189 69291961196 69303605147 :=
  .leaf slice bounds.1

end Direct300.S5952
