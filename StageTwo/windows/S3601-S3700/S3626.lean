import Direct300.Schedule

namespace Direct300.S3626

def slice : Slice := ⟨12969330978, 12972742363, 42207345163, 42218990172, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213212 := by decide +kernel

def plan : Schedule 12969330978 12972742363 42207345163 42218990172 :=
  .leaf slice bounds.1

end Direct300.S3626
