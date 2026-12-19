import Direct300.Schedule

namespace Direct300.S5468

def slice : Slice := ⟨19192240067, 19195589936, 63656289687, 63667933635, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209367 := by decide +kernel

def plan : Schedule 19192240067 19195589936 63656289687 63667933635 :=
  .leaf slice bounds.1

end Direct300.S5468
