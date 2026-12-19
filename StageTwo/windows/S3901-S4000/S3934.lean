import Direct300.Schedule

namespace Direct300.S3934

def slice : Slice := ⟨14018118074, 14021517137, 45794008065, 45805653076, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212442 := by decide +kernel

def plan : Schedule 14018118074 14021517137 45794008065 45805653076 :=
  .leaf slice bounds.1

end Direct300.S3934
