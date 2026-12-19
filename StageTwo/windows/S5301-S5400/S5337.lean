import Direct300.Schedule

namespace Direct300.S5337

def slice : Slice := ⟨18753173662, 18756527084, 62130932314, 62142576261, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209589 := by decide +kernel

def plan : Schedule 18753173662 18756527084 62130932314 62142576261 :=
  .leaf slice bounds.1

end Direct300.S5337
