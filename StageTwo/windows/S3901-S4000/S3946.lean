import Direct300.Schedule

namespace Direct300.S3946

def slice : Slice := ⟨14058904304, 14062302908, 45933748180, 45945393189, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212413 := by decide +kernel

def plan : Schedule 14058904304 14062302908 45933748180 45945393189 :=
  .leaf slice bounds.1

end Direct300.S3946
