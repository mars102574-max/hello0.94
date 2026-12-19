import Direct300.Schedule

namespace Direct300.S7080

def slice : Slice := ⟨24560693214, 24564005679, 82426336127, 82437980077, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207030 := by decide +kernel

def plan : Schedule 24560693214 24564005679 82426336127 82437980077 :=
  .leaf slice bounds.1

end Direct300.S7080
