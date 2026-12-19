import Direct300.Schedule

namespace Direct300.S3023

def slice : Slice := ⟨10904144167, 10907583360, 35185404475, 35197049487, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214950 := by decide +kernel

def plan : Schedule 10904144167 10907583360 35185404475 35197049487 :=
  .leaf slice bounds.1

end Direct300.S3023
