import Direct300.Schedule

namespace Direct300.S4131

def slice : Slice := ⟨14687007373, 14690399092, 48088074925, 48099719934, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211983 := by decide +kernel

def plan : Schedule 14687007373 14690399092 48088074925 48099719934 :=
  .leaf slice bounds.1

end Direct300.S4131
