import Direct300.Schedule

namespace Direct300.S0746

def slice : Slice := ⟨2877683092, 2881347826, 8675559842, 8687191813, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229046 := by decide +kernel

def plan : Schedule 2877683092 2881347826 8675559842 8687191813 :=
  .leaf slice bounds.1

end Direct300.S0746
