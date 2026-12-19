import Direct300.Schedule

namespace Direct300.S8084

def slice : Slice := ⟨27876710164, 27880003745, 94116861330, 94128505281, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205849 := by decide +kernel

def plan : Schedule 27876710164 27880003745 94116861330 94128505281 :=
  .leaf slice bounds.1

end Direct300.S8084
