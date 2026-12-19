import Direct300.Schedule

namespace Direct300.S3699

def slice : Slice := ⟨13218252937, 13221661301, 43057430851, 43069075859, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213023 := by decide +kernel

def plan : Schedule 13218252937 13221661301 43057430851 43069075859 :=
  .leaf slice bounds.1

end Direct300.S3699
