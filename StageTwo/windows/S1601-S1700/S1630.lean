import Direct300.Schedule

namespace Direct300.S1630

def slice : Slice := ⟨6052745044, 6056282078, 18963906342, 18975551355, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 221065 := by decide +kernel

def plan : Schedule 6052745044 6056282078 18963906342 18975551355 :=
  .leaf slice bounds.1

end Direct300.S1630
