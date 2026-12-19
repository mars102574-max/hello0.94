import Direct300.Schedule

namespace Direct300.S1209

def slice : Slice := ⟨4553811895, 4557398243, 14061357372, 14073002384, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 224147 := by decide +kernel

def plan : Schedule 4553811895 4557398243 14061357372 14073002384 :=
  .leaf slice bounds.1

end Direct300.S1209
