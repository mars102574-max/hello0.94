import Direct300.Schedule

namespace Direct300.S3744

def slice : Slice := ⟨13371588979, 13374995513, 43581456275, 43593101283, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212909 := by decide +kernel

def plan : Schedule 13371588979 13374995513 43581456275 43593101283 :=
  .leaf slice bounds.1

end Direct300.S3744
