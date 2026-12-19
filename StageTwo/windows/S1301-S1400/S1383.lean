import Direct300.Schedule

namespace Direct300.S1383

def slice : Slice := ⟨5175854751, 5179418740, 16087589014, 16099234025, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222750 := by decide +kernel

def plan : Schedule 5175854751 5179418740 16087589014 16099234025 :=
  .leaf slice bounds.1

end Direct300.S1383
