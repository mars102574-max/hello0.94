import Direct300.Schedule

namespace Direct300.S1266

def slice : Slice := ⟨4758016499, 4761595155, 14725122912, 14736767921, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223666 := by decide +kernel

def plan : Schedule 4758016499 4761595155 14725122912 14736767921 :=
  .leaf slice bounds.1

end Direct300.S1266
