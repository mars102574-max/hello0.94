import Direct300.Schedule

namespace Direct300.S5280

def slice : Slice := ⟨18561982956, 18565337954, 61467227198, 61478871145, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209688 := by decide +kernel

def plan : Schedule 18561982956 18565337954 61467227198 61478871145 :=
  .leaf slice bounds.1

end Direct300.S5280
