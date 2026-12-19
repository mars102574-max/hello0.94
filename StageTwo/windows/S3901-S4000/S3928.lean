import Direct300.Schedule

namespace Direct300.S3928

def slice : Slice := ⟨13997722893, 14001122186, 45724138010, 45735783020, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212456 := by decide +kernel

def plan : Schedule 13997722893 14001122186 45724138010 45735783020 :=
  .leaf slice bounds.1

end Direct300.S3928
