import Direct300.Schedule

namespace Direct300.S4095

def slice : Slice := ⟨14564881225, 14568274257, 47668854584, 47680499593, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212065 := by decide +kernel

def plan : Schedule 14564881225 14568274257 47668854584 47680499593 :=
  .leaf slice bounds.1

end Direct300.S4095
