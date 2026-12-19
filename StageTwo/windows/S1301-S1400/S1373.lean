import Direct300.Schedule

namespace Direct300.S1373

def slice : Slice := ⟨5140208274, 5143773462, 15971138921, 15982783930, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222825 := by decide +kernel

def plan : Schedule 5140208274 5143773462 15971138921 15982783930 :=
  .leaf slice bounds.1

end Direct300.S1373
