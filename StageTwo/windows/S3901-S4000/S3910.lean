import Direct300.Schedule

namespace Direct300.S3910

def slice : Slice := ⟨13936529056, 13939929041, 45514527840, 45526172851, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212500 := by decide +kernel

def plan : Schedule 13936529056 13939929041 45514527840 45526172851 :=
  .leaf slice bounds.1

end Direct300.S3910
