import Direct300.Schedule

namespace Direct300.S2797

def slice : Slice := ⟨10125542021, 10128993229, 32553632348, 32565277357, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215701 := by decide +kernel

def plan : Schedule 10125542021 10128993229 32553632348 32565277357 :=
  .leaf slice bounds.1

end Direct300.S2797
