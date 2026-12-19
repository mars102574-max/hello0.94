import Direct300.Schedule

namespace Direct300.S6333

def slice : Slice := ⟨22080403173, 22083731680, 73728305920, 73739949870, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208032 := by decide +kernel

def plan : Schedule 22080403173 22083731680 73728305920 73739949870 :=
  .leaf slice bounds.1

end Direct300.S6333
