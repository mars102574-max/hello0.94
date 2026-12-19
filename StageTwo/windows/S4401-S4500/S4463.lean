import Direct300.Schedule

namespace Direct300.S4463

def slice : Slice := ⟨15811090729, 15814470586, 51954120532, 51965764480, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211242 := by decide +kernel

def plan : Schedule 15811090729 15814470586 51954120532 51965764480 :=
  .leaf slice bounds.1

end Direct300.S4463
