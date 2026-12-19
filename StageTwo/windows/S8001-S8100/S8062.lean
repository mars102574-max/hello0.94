import Direct300.Schedule

namespace Direct300.S8062

def slice : Slice := ⟨27804246957, 27807540924, 93860694442, 93872338394, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205873 := by decide +kernel

def plan : Schedule 27804246957 27807540924 93860694442 93872338394 :=
  .leaf slice bounds.1

end Direct300.S8062
