import Direct300.Schedule

namespace Direct300.S4054

def slice : Slice := ⟨14425735225, 14429129768, 47191409200, 47203054207, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212159 := by decide +kernel

def plan : Schedule 14425735225 14429129768 47191409200 47203054207 :=
  .leaf slice bounds.1

end Direct300.S4054
