import Direct300.Schedule

namespace Direct300.S0531

def slice : Slice := ⟨2083657994, 2087382984, 6174686377, 6186318346, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232812 := by decide +kernel

def plan : Schedule 2083657994 2087382984 6174686377 6186318346 :=
  .leaf slice bounds.1

end Direct300.S0531
