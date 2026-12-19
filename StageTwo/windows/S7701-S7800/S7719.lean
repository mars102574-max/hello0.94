import Direct300.Schedule

namespace Direct300.S7719

def slice : Slice := ⟨26673363666, 26676663802, 89866819796, 89878463747, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206259 := by decide +kernel

def plan : Schedule 26673363666 26676663802 89866819796 89878463747 :=
  .leaf slice bounds.1

end Direct300.S7719
