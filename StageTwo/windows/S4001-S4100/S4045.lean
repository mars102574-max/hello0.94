import Direct300.Schedule

namespace Direct300.S4045

def slice : Slice := ⟨14395182666, 14398577543, 47086604113, 47098249122, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212180 := by decide +kernel

def plan : Schedule 14395182666 14398577543 47086604113 47098249122 :=
  .leaf slice bounds.1

end Direct300.S4045
