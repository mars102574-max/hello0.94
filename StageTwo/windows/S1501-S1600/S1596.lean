import Direct300.Schedule

namespace Direct300.S1596

def slice : Slice := ⟨5932426017, 5935966485, 18567976024, 18579621031, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221280 := by decide +kernel

def plan : Schedule 5932426017 5935966485 18567976024 18579621031 :=
  .leaf slice bounds.1

end Direct300.S1596
