import Direct300.Schedule

namespace Direct300.S1307

def slice : Slice := ⟨4904634717, 4908208070, 15202568299, 15214213306, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223335 := by decide +kernel

def plan : Schedule 4904634717 4908208070 15202568299 15214213306 :=
  .leaf slice bounds.1

end Direct300.S1307
