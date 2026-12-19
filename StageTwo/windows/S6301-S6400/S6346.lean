import Direct300.Schedule

namespace Direct300.S6346

def slice : Slice := ⟨22123671981, 22127000191, 73879677263, 73891321212, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208014 := by decide +kernel

def plan : Schedule 22123671981 22127000191 73879677263 73891321212 :=
  .leaf slice bounds.1

end Direct300.S6346
