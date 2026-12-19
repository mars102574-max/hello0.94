import Direct300.Schedule

namespace Direct300.S0577

def slice : Slice := ⟨2254667060, 2258377148, 6709756979, 6721388948, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231881 := by decide +kernel

def plan : Schedule 2254667060 2258377148 6709756979 6721388948 :=
  .leaf slice bounds.1

end Direct300.S0577
