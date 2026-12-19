import Direct300.Schedule

namespace Direct300.S6716

def slice : Slice := ⟨23353586815, 23356906855, 78187938544, 78199582495, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207503 := by decide +kernel

def plan : Schedule 23353586815 23356906855 78187938544 78199582495 :=
  .leaf slice bounds.1

end Direct300.S6716
