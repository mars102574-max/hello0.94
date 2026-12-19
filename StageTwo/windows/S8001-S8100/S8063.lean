import Direct300.Schedule

namespace Direct300.S8063

def slice : Slice := ⟨27807540924, 27810834872, 93872338394, 93883982341, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205872 := by decide +kernel

def plan : Schedule 27807540924 27810834872 93872338394 93883982341 :=
  .leaf slice bounds.1

end Direct300.S8063
