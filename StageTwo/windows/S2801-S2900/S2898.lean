import Direct300.Schedule

namespace Direct300.S2898

def slice : Slice := ⟨10473837469, 10477283181, 33729778299, 33741423306, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215357 := by decide +kernel

def plan : Schedule 10473837469 10477283181 33729778299 33741423306 :=
  .leaf slice bounds.1

end Direct300.S2898
