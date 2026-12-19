import Direct300.Schedule

namespace Direct300.S3657

def slice : Slice := ⟨13075064520, 13078474614, 42568340457, 42579985465, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213131 := by decide +kernel

def plan : Schedule 13075064520 13078474614 42568340457 42579985465 :=
  .leaf slice bounds.1

end Direct300.S3657
