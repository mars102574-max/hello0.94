import Direct300.Schedule

namespace Direct300.S8864

def slice : Slice := ⟨30440557747, 30443838334, 103199141867, 103210785814, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205037 := by decide +kernel

def plan : Schedule 30440557747 30443838334 103199141867 103210785814 :=
  .leaf slice bounds.1

end Direct300.S8864
