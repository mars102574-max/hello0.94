import Direct300.Schedule

namespace Direct300.S0578

def slice : Slice := ⟨2258377148, 2262086927, 6721388948, 6733020918, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231862 := by decide +kernel

def plan : Schedule 2258377148 2262086927 6721388948 6733020918 :=
  .leaf slice bounds.1

end Direct300.S0578
