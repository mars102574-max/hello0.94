import Direct300.Schedule

namespace Direct300.S6541

def slice : Slice := ⟨22772246894, 22775570736, 76150247396, 76161891347, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207741 := by decide +kernel

def plan : Schedule 22772246894 22775570736 76150247396 76161891347 :=
  .leaf slice bounds.1

end Direct300.S6541
