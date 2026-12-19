import Direct300.Schedule

namespace Direct300.S3839

def slice : Slice := ⟨13695030979, 13698433727, 44687732171, 44699377179, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212672 := by decide +kernel

def plan : Schedule 13695030979 13698433727 44687732171 44699377179 :=
  .leaf slice bounds.1

end Direct300.S3839
