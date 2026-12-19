import Direct300.Schedule

namespace Direct300.S2037

def slice : Slice := ⟨7484727908, 7488229011, 23703425180, 23715070190, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218819 := by decide +kernel

def plan : Schedule 7484727908 7488229011 23703425180 23715070190 :=
  .leaf slice bounds.1

end Direct300.S2037
