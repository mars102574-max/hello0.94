import Direct300.Schedule

namespace Direct300.S5258

def slice : Slice := ⟨18488165944, 18491521555, 61211060310, 61222704258, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209726 := by decide +kernel

def plan : Schedule 18488165944 18491521555 61211060310 61222704258 :=
  .leaf slice bounds.1

end Direct300.S5258
