import Direct300.Schedule

namespace Direct300.S1869

def slice : Slice := ⟨6895395506, 6898910399, 21747063596, 21758708606, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219681 := by decide +kernel

def plan : Schedule 6895395506 6898910399 21747063596 21758708606 :=
  .leaf slice bounds.1

end Direct300.S1869
