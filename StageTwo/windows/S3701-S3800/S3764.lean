import Direct300.Schedule

namespace Direct300.S3764

def slice : Slice := ⟨13439712003, 13443117732, 43814356462, 43826001473, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212859 := by decide +kernel

def plan : Schedule 13439712003 13443117732 43814356462 43826001473 :=
  .leaf slice bounds.1

end Direct300.S3764
