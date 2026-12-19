import Direct300.Schedule

namespace Direct300.S0834

def slice : Slice := ⟨3199320430, 3202965809, 9699173169, 9710805140, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227837 := by decide +kernel

def plan : Schedule 3199320430 3202965809 9699173169 9710805140 :=
  .leaf slice bounds.1

end Direct300.S0834
