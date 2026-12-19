import Direct300.Schedule

namespace Direct300.S2576

def slice : Slice := ⟨9361423376, 9364887402, 29980085263, 29991730272, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216502 := by decide +kernel

def plan : Schedule 9361423376 9364887402 29980085263 29991730272 :=
  .leaf slice bounds.1

end Direct300.S2576
