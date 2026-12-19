import Direct300.Schedule

namespace Direct300.S5018

def slice : Slice := ⟨17681997673, 17685360160, 58416512451, 58428156401, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210156 := by decide +kernel

def plan : Schedule 17681997673 17685360160 58416512451 58428156401 :=
  .leaf slice bounds.1

end Direct300.S5018
