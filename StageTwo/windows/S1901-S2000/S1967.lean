import Direct300.Schedule

namespace Direct300.S1967

def slice : Slice := ⟨7239453531, 7242960223, 22888274521, 22899919530, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219169 := by decide +kernel

def plan : Schedule 7239453531 7242960223 22888274521 22899919530 :=
  .leaf slice bounds.1

end Direct300.S1967
