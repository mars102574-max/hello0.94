import Direct300.Schedule

namespace Direct300.S6849

def slice : Slice := ⟨23794965411, 23798282632, 79736583814, 79748227762, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207327 := by decide +kernel

def plan : Schedule 23794965411 23798282632 79736583814 79748227762 :=
  .leaf slice bounds.1

end Direct300.S6849
