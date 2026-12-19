import Direct300.Schedule

namespace Direct300.S0789

def slice : Slice := ⟨3035059705, 3038714686, 9175734539, 9187366506, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 228437 := by decide +kernel

def plan : Schedule 3035059705 3038714686 9175734539 9187366506 :=
  .leaf slice bounds.1

end Direct300.S0789
