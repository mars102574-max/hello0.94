import Direct300.Schedule

namespace Direct300.S2392

def slice : Slice := ⟨8722982018, 8726457665, 27837403527, 27849048536, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217228 := by decide +kernel

def plan : Schedule 8722982018 8726457665 27837403527 27849048536 :=
  .leaf slice bounds.1

end Direct300.S2392
