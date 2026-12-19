import Direct300.Schedule

namespace Direct300.S4236

def slice : Slice := ⟨15042941460, 15046329419, 49310800913, 49322445922, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211748 := by decide +kernel

def plan : Schedule 15042941460 15046329419 49310800913 49322445922 :=
  .leaf slice bounds.1

end Direct300.S4236
