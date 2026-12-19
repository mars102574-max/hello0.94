import Direct300.Schedule

namespace Direct300.S1519

def slice : Slice := ⟨5659497426, 5663045979, 17671310298, 17682955307, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221785 := by decide +kernel

def plan : Schedule 5659497426 5663045979 17671310298 17682955307 :=
  .leaf slice bounds.1

end Direct300.S1519
