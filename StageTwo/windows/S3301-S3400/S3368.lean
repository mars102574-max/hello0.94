import Direct300.Schedule

namespace Direct300.S3368

def slice : Slice := ⟨12087758532, 12091181149, 39202932729, 39214577740, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213914 := by decide +kernel

def plan : Schedule 12087758532 12091181149 39202932729 39214577740 :=
  .leaf slice bounds.1

end Direct300.S3368
