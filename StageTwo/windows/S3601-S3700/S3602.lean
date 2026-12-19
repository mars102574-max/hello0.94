import Direct300.Schedule

namespace Direct300.S3602

def slice : Slice := ⟨12887445159, 12890857551, 41927864937, 41939509945, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213275 := by decide +kernel

def plan : Schedule 12887445159 12890857551 41927864937 41939509945 :=
  .leaf slice bounds.1

end Direct300.S3602
