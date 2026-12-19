import Direct300.Schedule

namespace Direct300.S3884

def slice : Slice := ⟨13848115894, 13851516884, 45211757595, 45223402604, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212562 := by decide +kernel

def plan : Schedule 13848115894 13851516884 45211757595 45223402604 :=
  .leaf slice bounds.1

end Direct300.S3884
