import Direct300.Schedule

namespace Direct300.S3632

def slice : Slice := ⟨12989798661, 12993209795, 42277215221, 42288860229, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213196 := by decide +kernel

def plan : Schedule 12989798661 12993209795 42277215221 42288860229 :=
  .leaf slice bounds.1

end Direct300.S3632
