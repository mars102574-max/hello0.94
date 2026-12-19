import Direct300.Schedule

namespace Direct300.S3696

def slice : Slice := ⟨13208027598, 13211436086, 43022495822, 43034140834, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213031 := by decide +kernel

def plan : Schedule 13208027598 13211436086 43022495822 43034140834 :=
  .leaf slice bounds.1

end Direct300.S3696
