import Direct300.Schedule

namespace Direct300.S1128

def slice : Slice := ⟨4263112405, 4266706351, 13118972240, 13130604205, 11631965⟩

theorem bounds : slice.Valid ∧ slice.pages = 224622 := by decide +kernel

def plan : Schedule 4263112405 4266706351 13118972240 13130604205 :=
  .leaf slice bounds.1

end Direct300.S1128
