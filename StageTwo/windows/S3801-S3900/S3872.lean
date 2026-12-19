import Direct300.Schedule

namespace Direct300.S3872

def slice : Slice := ⟨13807300978, 13810702435, 45072017481, 45083662490, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212592 := by decide +kernel

def plan : Schedule 13807300978 13810702435 45072017481 45083662490 :=
  .leaf slice bounds.1

end Direct300.S3872
