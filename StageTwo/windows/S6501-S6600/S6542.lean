import Direct300.Schedule

namespace Direct300.S6542

def slice : Slice := ⟨22775570736, 22778894555, 76161891347, 76173535295, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207739 := by decide +kernel

def plan : Schedule 22775570736 22778894555 76161891347 76173535295 :=
  .leaf slice bounds.1

end Direct300.S6542
