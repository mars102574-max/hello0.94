import Direct300.Schedule

namespace Direct300.S3781

def slice : Slice := ⟨13497603936, 13501008983, 44012321624, 44023966632, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212816 := by decide +kernel

def plan : Schedule 13497603936 13501008983 44012321624 44023966632 :=
  .leaf slice bounds.1

end Direct300.S3781
