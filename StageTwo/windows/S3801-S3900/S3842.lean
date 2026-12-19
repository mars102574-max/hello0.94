import Direct300.Schedule

namespace Direct300.S3842

def slice : Slice := ⟨13705239106, 13708641737, 44722667198, 44734312210, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212665 := by decide +kernel

def plan : Schedule 13705239106 13708641737 44722667198 44734312210 :=
  .leaf slice bounds.1

end Direct300.S3842
