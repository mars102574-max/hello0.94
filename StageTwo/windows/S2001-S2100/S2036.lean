import Direct300.Schedule

namespace Direct300.S2036

def slice : Slice := ⟨7481226727, 7484727908, 23691780170, 23703425180, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218824 := by decide +kernel

def plan : Schedule 7481226727 7484727908 23691780170 23703425180 :=
  .leaf slice bounds.1

end Direct300.S2036
