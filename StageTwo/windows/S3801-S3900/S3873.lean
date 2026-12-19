import Direct300.Schedule

namespace Direct300.S3873

def slice : Slice := ⟨13810702435, 13814103853, 45083662490, 45095307499, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212589 := by decide +kernel

def plan : Schedule 13810702435 13814103853 45083662490 45095307499 :=
  .leaf slice bounds.1

end Direct300.S3873
