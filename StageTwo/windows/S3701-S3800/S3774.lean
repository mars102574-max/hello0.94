import Direct300.Schedule

namespace Direct300.S3774

def slice : Slice := ⟨13473767484, 13477172811, 43930806559, 43942451567, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212833 := by decide +kernel

def plan : Schedule 13473767484 13477172811 43930806559 43942451567 :=
  .leaf slice bounds.1

end Direct300.S3774
