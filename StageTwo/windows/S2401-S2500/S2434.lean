import Direct300.Schedule

namespace Direct300.S2434

def slice : Slice := ⟨8868902914, 8872375824, 28326493926, 28338138932, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 217057 := by decide +kernel

def plan : Schedule 8868902914 8872375824 28326493926 28338138932 :=
  .leaf slice bounds.1

end Direct300.S2434
