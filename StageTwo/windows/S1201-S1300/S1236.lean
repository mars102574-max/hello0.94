import Direct300.Schedule

namespace Direct300.S1236

def slice : Slice := ⟨4650595084, 4654177740, 14375772629, 14387417638, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223916 := by decide +kernel

def plan : Schedule 4650595084 4654177740 14375772629 14387417638 :=
  .leaf slice bounds.1

end Direct300.S1236
