import Direct300.Schedule

namespace Direct300.S2725

def slice : Slice := ⟨9876907860, 9880363119, 31715191669, 31726836677, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215954 := by decide +kernel

def plan : Schedule 9876907860 9880363119 31715191669 31726836677 :=
  .leaf slice bounds.1

end Direct300.S2725
