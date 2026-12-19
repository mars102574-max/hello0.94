import Direct300.Schedule

namespace Direct300.S6769

def slice : Slice := ⟨23529519485, 23532838394, 78805067862, 78816711810, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207432 := by decide +kernel

def plan : Schedule 23529519485 23532838394 78805067862 78816711810 :=
  .leaf slice bounds.1

end Direct300.S6769
