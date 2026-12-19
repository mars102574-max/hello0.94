import Direct300.Schedule

namespace Direct300.S8853

def slice : Slice := ⟨30404470241, 30407751003, 103071058423, 103082702373, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205048 := by decide +kernel

def plan : Schedule 30404470241 30407751003 103071058423 103082702373 :=
  .leaf slice bounds.1

end Direct300.S8853
