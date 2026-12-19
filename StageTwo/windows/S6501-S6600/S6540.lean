import Direct300.Schedule

namespace Direct300.S6540

def slice : Slice := ⟨22768923031, 22772246894, 76138603450, 76150247396, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207742 := by decide +kernel

def plan : Schedule 22768923031 22772246894 76138603450 76150247396 :=
  .leaf slice bounds.1

end Direct300.S6540
