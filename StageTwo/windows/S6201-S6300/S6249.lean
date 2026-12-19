import Direct300.Schedule

namespace Direct300.S6249

def slice : Slice := ⟨21800726726, 21804057164, 72750214170, 72761858119, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208153 := by decide +kernel

def plan : Schedule 21800726726 21804057164 72750214170 72761858119 :=
  .leaf slice bounds.1

end Direct300.S6249
