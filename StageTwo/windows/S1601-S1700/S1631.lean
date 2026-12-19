import Direct300.Schedule

namespace Direct300.S1631

def slice : Slice := ⟨6056282078, 6059819011, 18975551355, 18987196362, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221059 := by decide +kernel

def plan : Schedule 6056282078 6059819011 18975551355 18987196362 :=
  .leaf slice bounds.1

end Direct300.S1631
