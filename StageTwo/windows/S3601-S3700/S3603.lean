import Direct300.Schedule

namespace Direct300.S3603

def slice : Slice := ⟨12890857551, 12894269902, 41939509945, 41951154956, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213272 := by decide +kernel

def plan : Schedule 12890857551 12894269902 41939509945 41951154956 :=
  .leaf slice bounds.1

end Direct300.S3603
