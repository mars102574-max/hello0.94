import Direct300.Schedule

namespace Direct300.S3947

def slice : Slice := ⟨14062302908, 14065701474, 45945393189, 45957038199, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212411 := by decide +kernel

def plan : Schedule 14062302908 14065701474 45945393189 45957038199 :=
  .leaf slice bounds.1

end Direct300.S3947
