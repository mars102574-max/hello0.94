import Direct300.Schedule

namespace Direct300.S1617

def slice : Slice := ⟨6006754494, 6010292832, 18812521219, 18824166231, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221147 := by decide +kernel

def plan : Schedule 6006754494 6010292832 18812521219 18824166231 :=
  .leaf slice bounds.1

end Direct300.S1617
