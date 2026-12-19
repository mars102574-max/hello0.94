import Direct300.Schedule

namespace Direct300.S3883

def slice : Slice := ⟨13844714865, 13848115894, 45200112587, 45211757595, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212565 := by decide +kernel

def plan : Schedule 13844714865 13848115894 45200112587 45211757595 :=
  .leaf slice bounds.1

end Direct300.S3883
