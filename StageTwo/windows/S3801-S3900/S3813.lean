import Direct300.Schedule

namespace Direct300.S3813

def slice : Slice := ⟨13606545689, 13609949463, 44384961925, 44396606934, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212736 := by decide +kernel

def plan : Schedule 13606545689 13609949463 44384961925 44396606934 :=
  .leaf slice bounds.1

end Direct300.S3813
