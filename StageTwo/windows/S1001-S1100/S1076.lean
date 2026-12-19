import Direct300.Schedule

namespace Direct300.S1076

def slice : Slice := ⟨4076018384, 4079620276, 12514109818, 12525741787, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225119 := by decide +kernel

def plan : Schedule 4076018384 4079620276 12514109818 12525741787 :=
  .leaf slice bounds.1

end Direct300.S1076
