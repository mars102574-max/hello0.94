import Direct300.Schedule

namespace Direct300.S1105

def slice : Slice := ⟨4180410207, 4184007618, 12851436937, 12863068907, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224839 := by decide +kernel

def plan : Schedule 4180410207 4184007618 12851436937 12863068907 :=
  .leaf slice bounds.1

end Direct300.S1105
