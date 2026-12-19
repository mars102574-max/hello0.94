import Direct300.Schedule

namespace Direct300.S3488

def slice : Slice := ⟨12498152986, 12501570266, 40600333863, 40611978871, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213580 := by decide +kernel

def plan : Schedule 12498152986 12501570266 40600333863 40611978871 :=
  .leaf slice bounds.1

end Direct300.S3488
