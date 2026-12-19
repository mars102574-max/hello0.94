import Direct300.Schedule

namespace Direct300.S4293

def slice : Slice := ⟨15235999010, 15239384970, 49974566451, 49986211461, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211623 := by decide +kernel

def plan : Schedule 15235999010 15239384970 49974566451 49986211461 :=
  .leaf slice bounds.1

end Direct300.S4293
