import Direct300.Schedule

namespace Direct300.S9339

def slice : Slice := ⟨31997085642, 32000358910, 108730017835, 108741661783, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204580 := by decide +kernel

def plan : Schedule 31997085642 32000358910 108730017835 108741661783 :=
  .leaf slice bounds.1

end Direct300.S9339
