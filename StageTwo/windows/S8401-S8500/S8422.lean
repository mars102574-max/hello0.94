import Direct300.Schedule

namespace Direct300.S8422

def slice : Slice := ⟨28988957457, 28992245248, 98052516227, 98064160181, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 205487 := by decide +kernel

def plan : Schedule 28988957457 28992245248 98052516227 98064160181 :=
  .leaf slice bounds.1

end Direct300.S8422
