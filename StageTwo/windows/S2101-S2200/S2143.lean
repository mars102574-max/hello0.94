import Direct300.Schedule

namespace Direct300.S2143

def slice : Slice := ⟨7855416792, 7858909818, 24937796178, 24949441191, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218315 := by decide +kernel

def plan : Schedule 7855416792 7858909818 24937796178 24949441191 :=
  .leaf slice bounds.1

end Direct300.S2143
