import Direct300.Schedule

namespace Direct300.S8401

def slice : Slice := ⟨28919909990, 28923198132, 97807993293, 97819637240, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205509 := by decide +kernel

def plan : Schedule 28919909990 28923198132 97807993293 97819637240 :=
  .leaf slice bounds.1

end Direct300.S8401
