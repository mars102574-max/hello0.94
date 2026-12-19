import Direct300.Schedule

namespace Direct300.S4659

def slice : Slice := ⟨16472914875, 16476288343, 54236334615, 54247978566, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210842 := by decide +kernel

def plan : Schedule 16472914875 16476288343 54236334615 54247978566 :=
  .leaf slice bounds.1

end Direct300.S4659
