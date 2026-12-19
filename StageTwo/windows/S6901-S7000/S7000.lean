import Direct300.Schedule

namespace Direct300.S7000

def slice : Slice := ⟨24295630246, 24298944338, 81494820175, 81506464123, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207131 := by decide +kernel

def plan : Schedule 24295630246 24298944338 81494820175 81506464123 :=
  .leaf slice bounds.1

end Direct300.S7000
