import Direct300.Schedule

namespace Direct300.S8394

def slice : Slice := ⟨28896892521, 28900180782, 97726485645, 97738129597, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205517 := by decide +kernel

def plan : Schedule 28896892521 28900180782 97726485645 97738129597 :=
  .leaf slice bounds.1

end Direct300.S8394
