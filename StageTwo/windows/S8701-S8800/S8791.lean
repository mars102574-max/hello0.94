import Direct300.Schedule

namespace Direct300.S8791

def slice : Slice := ⟨30201031936, 30204313685, 102349133561, 102360777509, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205110 := by decide +kernel

def plan : Schedule 30201031936 30204313685 102349133561 102360777509 :=
  .leaf slice bounds.1

end Direct300.S8791
