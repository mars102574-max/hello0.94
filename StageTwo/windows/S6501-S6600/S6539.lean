import Direct300.Schedule

namespace Direct300.S6539

def slice : Slice := ⟨22765599145, 22768923031, 76126959498, 76138603450, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207743 := by decide +kernel

def plan : Schedule 22765599145 22768923031 76126959498 76138603450 :=
  .leaf slice bounds.1

end Direct300.S6539
