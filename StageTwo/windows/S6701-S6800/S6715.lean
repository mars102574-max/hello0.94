import Direct300.Schedule

namespace Direct300.S6715

def slice : Slice := ⟨23350266754, 23353586815, 78176294594, 78187938544, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207504 := by decide +kernel

def plan : Schedule 23350266754 23353586815 78176294594 78187938544 :=
  .leaf slice bounds.1

end Direct300.S6715
