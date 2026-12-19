import Direct300.Schedule

namespace Direct300.S3022

def slice : Slice := ⟨10900704924, 10904144167, 35173759468, 35185404475, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214953 := by decide +kernel

def plan : Schedule 10900704924 10904144167 35173759468 35185404475 :=
  .leaf slice bounds.1

end Direct300.S3022
