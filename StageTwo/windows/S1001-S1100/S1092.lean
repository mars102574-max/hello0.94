import Direct300.Schedule

namespace Direct300.S1092

def slice : Slice := ⟨4133629943, 4137229347, 12700221331, 12711853301, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224963 := by decide +kernel

def plan : Schedule 4133629943 4137229347 12700221331 12711853301 :=
  .leaf slice bounds.1

end Direct300.S1092
