import Direct300.Schedule

namespace Direct300.S5017

def slice : Slice := ⟨17678635157, 17681997673, 58404868502, 58416512451, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210158 := by decide +kernel

def plan : Schedule 17678635157 17681997673 58404868502 58416512451 :=
  .leaf slice bounds.1

end Direct300.S5017
