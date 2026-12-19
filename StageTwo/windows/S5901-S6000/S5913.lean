import Direct300.Schedule

namespace Direct300.S5913

def slice : Slice := ⟨20680362113, 20683700568, 68837847170, 68849491118, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208654 := by decide +kernel

def plan : Schedule 20680362113 20683700568 68837847170 68849491118 :=
  .leaf slice bounds.1

end Direct300.S5913
