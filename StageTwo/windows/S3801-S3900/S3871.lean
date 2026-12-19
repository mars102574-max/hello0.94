import Direct300.Schedule

namespace Direct300.S3871

def slice : Slice := ⟨13803899483, 13807300978, 45060372474, 45072017481, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212594 := by decide +kernel

def plan : Schedule 13803899483 13807300978 45060372474 45072017481 :=
  .leaf slice bounds.1

end Direct300.S3871
