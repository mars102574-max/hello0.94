import Direct300.Schedule

namespace Direct300.S0427

def slice : Slice := ⟨1694259107, 1698023750, 4964961535, 4976593505, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235291 := by decide +kernel

def plan : Schedule 1694259107 1698023750 4964961535 4976593505 :=
  .leaf slice bounds.1

end Direct300.S0427
