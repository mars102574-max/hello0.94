import Direct300.Schedule

namespace Direct300.S7312

def slice : Slice := ⟨25328649327, 25331957181, 85127732389, 85139376339, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206741 := by decide +kernel

def plan : Schedule 25328649327 25331957181 85127732389 85139376339 :=
  .leaf slice bounds.1

end Direct300.S7312
