import Direct300.Schedule

namespace Direct300.S1104

def slice : Slice := ⟨4176812644, 4180410207, 12839804968, 12851436937, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224848 := by decide +kernel

def plan : Schedule 4176812644 4180410207 12839804968 12851436937 :=
  .leaf slice bounds.1

end Direct300.S1104
