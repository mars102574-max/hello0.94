import Direct300.Schedule

namespace Direct300.S2729

def slice : Slice := ⟨9890728555, 9894183586, 31761771707, 31773416716, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215940 := by decide +kernel

def plan : Schedule 9890728555 9894183586 31761771707 31773416716 :=
  .leaf slice bounds.1

end Direct300.S2729
