import Direct300.Schedule

namespace Direct300.S6334

def slice : Slice := ⟨22083731680, 22087060164, 73739949870, 73751593820, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208031 := by decide +kernel

def plan : Schedule 22083731680 22087060164 73739949870 73751593820 :=
  .leaf slice bounds.1

end Direct300.S6334
