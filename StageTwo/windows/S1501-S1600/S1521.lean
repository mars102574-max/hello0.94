import Direct300.Schedule

namespace Direct300.S1521

def slice : Slice := ⟨5666594425, 5670142762, 17694600318, 17706245325, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221772 := by decide +kernel

def plan : Schedule 5666594425 5670142762 17694600318 17706245325 :=
  .leaf slice bounds.1

end Direct300.S1521
