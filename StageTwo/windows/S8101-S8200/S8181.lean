import Direct300.Schedule

namespace Direct300.S8181

def slice : Slice := ⟨28196106262, 28199398154, 95246324423, 95257968372, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205744 := by decide +kernel

def plan : Schedule 28196106262 28199398154 95246324423 95257968372 :=
  .leaf slice bounds.1

end Direct300.S8181
