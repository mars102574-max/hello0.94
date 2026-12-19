import Direct300.Schedule

namespace Direct300.S6646

def slice : Slice := ⟨23121130616, 23124452163, 77372862086, 77384506033, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207597 := by decide +kernel

def plan : Schedule 23121130616 23124452163 77372862086 77384506033 :=
  .leaf slice bounds.1

end Direct300.S6646
