import Direct300.Schedule

namespace Direct300.S1227

def slice : Slice := ⟨4618345086, 4621928962, 14270967545, 14282612553, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223993 := by decide +kernel

def plan : Schedule 4618345086 4621928962 14270967545 14282612553 :=
  .leaf slice bounds.1

end Direct300.S1227
