import Direct300.Schedule

namespace Direct300.S5863

def slice : Slice := ⟨20513407901, 20516747591, 68255649702, 68267293648, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208731 := by decide +kernel

def plan : Schedule 20513407901 20516747591 68255649702 68267293648 :=
  .leaf slice bounds.1

end Direct300.S5863
