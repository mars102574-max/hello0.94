import Direct300.Schedule

namespace Direct300.S1961

def slice : Slice := ⟨7218411667, 7221918848, 22818404466, 22830049475, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219199 := by decide +kernel

def plan : Schedule 7218411667 7221918848 22818404466 22830049475 :=
  .leaf slice bounds.1

end Direct300.S1961
