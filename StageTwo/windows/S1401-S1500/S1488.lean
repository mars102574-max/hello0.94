import Direct300.Schedule

namespace Direct300.S1488

def slice : Slice := ⟨5549438361, 5552990296, 17310315005, 17321960014, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221996 := by decide +kernel

def plan : Schedule 5549438361 5552990296 17310315005 17321960014 :=
  .leaf slice bounds.1

end Direct300.S1488
