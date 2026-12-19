import Direct300.Schedule

namespace Direct300.S8182

def slice : Slice := ⟨28199398154, 28202690029, 95257968372, 95269612321, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205743 := by decide +kernel

def plan : Schedule 28199398154 28202690029 95257968372 95269612321 :=
  .leaf slice bounds.1

end Direct300.S8182
