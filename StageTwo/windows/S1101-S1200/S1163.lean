import Direct300.Schedule

namespace Direct300.S1163

def slice : Slice := ⟨4388812905, 4392401726, 13526091174, 13537723143, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224302 := by decide +kernel

def plan : Schedule 4388812905 4392401726 13526091174 13537723143 :=
  .leaf slice bounds.1

end Direct300.S1163
