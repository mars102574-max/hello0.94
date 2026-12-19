import Direct300.Schedule

namespace Direct300.S3844

def slice : Slice := ⟨13712044328, 13715446880, 44745957220, 44757602229, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212660 := by decide +kernel

def plan : Schedule 13712044328 13715446880 44745957220 44757602229 :=
  .leaf slice bounds.1

end Direct300.S3844
