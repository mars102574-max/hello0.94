import Direct300.Schedule

namespace Direct300.S7081

def slice : Slice := ⟨24564005679, 24567318123, 82437980077, 82449624025, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207028 := by decide +kernel

def plan : Schedule 24564005679 24567318123 82437980077 82449624025 :=
  .leaf slice bounds.1

end Direct300.S7081
