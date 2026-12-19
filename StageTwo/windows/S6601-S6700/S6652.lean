import Direct300.Schedule

namespace Direct300.S6652

def slice : Slice := ⟨23141059575, 23144380993, 77442725780, 77454369731, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207589 := by decide +kernel

def plan : Schedule 23141059575 23144380993 77442725780 77454369731 :=
  .leaf slice bounds.1

end Direct300.S6652
