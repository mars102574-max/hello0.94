import Direct300.Schedule

namespace Direct300.S6295

def slice : Slice := ⟨21953902968, 21957232344, 73285835845, 73297479791, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208086 := by decide +kernel

def plan : Schedule 21953902968 21957232344 73285835845 73297479791 :=
  .leaf slice bounds.1

end Direct300.S6295
