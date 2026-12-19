import Direct300.Schedule

namespace Direct300.S6430

def slice : Slice := ⟨22403162626, 22406488937, 74857769012, 74869412962, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207895 := by decide +kernel

def plan : Schedule 22403162626 22406488937 74857769012 74869412962 :=
  .leaf slice bounds.1

end Direct300.S6430
