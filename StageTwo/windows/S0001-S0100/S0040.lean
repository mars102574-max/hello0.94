import Direct300.Schedule

namespace Direct300.S0040

def slice : Slice := ⟨177951017, 182230574, 457655726, 469351159, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 267473 := by decide +kernel

def plan : Schedule 177951017 182230574 457655726 469351159 :=
  .leaf slice bounds.1

end Direct300.S0040
