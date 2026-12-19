import Direct300.Schedule

namespace Direct300.S0326

def slice : Slice := ⟨1310887376, 1314711645, 3787982057, 3799642325, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 239017 := by decide +kernel

def plan : Schedule 1310887376 1314711645 3787982057 3799642325 :=
  .leaf slice bounds.1

end Direct300.S0326
