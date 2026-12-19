import Direct300.Schedule

namespace Direct300.S1124

def slice : Slice := ⟨4248735125, 4252329669, 13072444357, 13084076328, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224659 := by decide +kernel

def plan : Schedule 4248735125 4252329669 13072444357 13084076328 :=
  .leaf slice bounds.1

end Direct300.S1124
