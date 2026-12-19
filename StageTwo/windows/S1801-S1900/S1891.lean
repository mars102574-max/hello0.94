import Direct300.Schedule

namespace Direct300.S1891

def slice : Slice := ⟨6972703348, 6976216359, 22003253805, 22014898813, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219564 := by decide +kernel

def plan : Schedule 6972703348 6976216359 22003253805 22014898813 :=
  .leaf slice bounds.1

end Direct300.S1891
