import Direct300.Schedule

namespace Direct300.S7226

def slice : Slice := ⟨25044100527, 25047410071, 84126352740, 84137996690, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206847 := by decide +kernel

def plan : Schedule 25044100527 25047410071 84126352740 84137996690 :=
  .leaf slice bounds.1

end Direct300.S7226
