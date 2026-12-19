import Direct300.Schedule

namespace Direct300.S6850

def slice : Slice := ⟨23798282632, 23801599833, 79748227762, 79759871714, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207326 := by decide +kernel

def plan : Schedule 23798282632 23801599833 79748227762 79759871714 :=
  .leaf slice bounds.1

end Direct300.S6850
