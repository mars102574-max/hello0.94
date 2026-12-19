import Direct300.Schedule

namespace Direct300.S4261

def slice : Slice := ⟨15127629859, 15131016937, 49601926150, 49613571158, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211693 := by decide +kernel

def plan : Schedule 15127629859 15131016937 49601926150 49613571158 :=
  .leaf slice bounds.1

end Direct300.S4261
