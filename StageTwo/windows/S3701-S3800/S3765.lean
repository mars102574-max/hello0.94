import Direct300.Schedule

namespace Direct300.S3765

def slice : Slice := ⟨13443117732, 13446523420, 43826001473, 43837646481, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212856 := by decide +kernel

def plan : Schedule 13443117732 13446523420 43826001473 43837646481 :=
  .leaf slice bounds.1

end Direct300.S3765
