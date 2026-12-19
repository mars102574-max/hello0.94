import Direct300.Schedule

namespace Direct300.S1093

def slice : Slice := ⟨4137229347, 4140828596, 12711853301, 12723485269, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224954 := by decide +kernel

def plan : Schedule 4137229347 4140828596 12711853301 12723485269 :=
  .leaf slice bounds.1

end Direct300.S1093
