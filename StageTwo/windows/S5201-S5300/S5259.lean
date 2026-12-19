import Direct300.Schedule

namespace Direct300.S5259

def slice : Slice := ⟨18491521555, 18494877139, 61222704258, 61234348209, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209724 := by decide +kernel

def plan : Schedule 18491521555 18494877139 61222704258 61234348209 :=
  .leaf slice bounds.1

end Direct300.S5259
